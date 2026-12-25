"""Write each formula, compare its hash with the ledger, refute it with CaDiCaL and replay the certificate.

usage: python3 replay.py [-j WORKERS] [GROUP ...]

Without a group, all 168 formulas of ledger.tsv and the three formulas of the companion paper are checked.
Groups: split chord stage small isolated ends single_lower single_upper three
The largest formulas take several minutes each and several gigabytes of disk space.
"""
import argparse, hashlib, json, pathlib, subprocess, sys, tempfile, threading
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
PYTHON = ("ordered", "special3", "isolated")
THREE = [("three", "two", ["9", "1"], "8fde8687d953b2fea30ddf3e5f32ea1ada3266de05a63fbba11c944193922db2"),
         ("three", "two", ["7", "3"], "43244f34d2205e462beaebc83d98750d9ff03be54795b6739e6d364db3833b3a"),
         ("three", "weak", ["14"], "38b77127b0010ec3f438ebde6ab1257aa0713cd7817fc9a07b0b50a3fbec4ce3")]


def write_python(name, out, params):
    """The Python generators stream their clauses. The header is filled in at the end."""
    sys.path.insert(0, str(here))
    module, count = __import__(name), 0
    with open(out, "w") as f:
        f.write(f"p cnf {0:16} {0:16}\n")

        def add(*c):
            nonlocal count
            c = c[0] if len(c) == 1 and not isinstance(c[0], int) else c
            f.write(" ".join(map(str, c)) + " 0\n")
            count += 1
        if name == "isolated":
            v = module.formula(*params, send=add)
        else:
            v = module.formula(*params, stream=add, view=None)[0]
        f.seek(0)
        f.write(f"p cnf {v:16} {count:16}\n")


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while b := f.read(1 << 22):
            h.update(b)
    return h.hexdigest()


def check(row, d):
    group, gen, params, want = row
    with tempfile.TemporaryDirectory(dir=d) as t:
        cnf, lrat = pathlib.Path(t, "f.cnf"), pathlib.Path(t, "f.lrat")
        cmd = [sys.executable, __file__, "--write", gen, cnf, *params] if gen in PYTHON else [d / gen, *params, cnf]
        subprocess.run(cmd, check=True, stderr=subprocess.DEVNULL)
        if sha(cnf) != want:
            return "the formula differs from the ledger"
        if subprocess.run(["cadical", "--seed=0", "-q", "--lrat", "--no-binary", cnf, lrat],
                          stdout=subprocess.DEVNULL).returncode != 20:
            return "not refuted"
        r = subprocess.run([sys.executable, "-I", here / "es7.py", "replay", cnf, lrat], capture_output=True, text=True)
        r = json.loads(r.stdout) if r.returncode == 0 else {}
        return r["derived_clauses"] if r.get("unsat_verified") is True and r.get("cnf_sha256") == want else "certificate rejected"


if __name__ == "__main__":
    if sys.argv[1:2] == ["--write"]:
        write_python(sys.argv[2], sys.argv[3], [int(x) for x in sys.argv[4:]])
        sys.exit()
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("-j", type=int, default=2)
    a.add_argument("groups", nargs="*")
    a = a.parse_args()
    rows = [l.split("\t") for l in (here / "ledger.tsv").read_text().splitlines()[1:]]
    rows = [(g, p, k.split(), h) for g, p, k, h in rows] + THREE
    rows = [r for r in rows if not a.groups or r[0] in a.groups]
    lock, steps, bad = threading.Lock(), 0, 0
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(a.j) as pool:
        d = pathlib.Path(d)
        for g in {r[1] for r in rows} - set(PYTHON):
            subprocess.run(["c++", "-std=c++17", "-O2", here / f"{g}.cpp", "-o", d / g], check=True)

        def one(r):
            global steps, bad
            x = check(r, d)
            with lock:
                good = isinstance(x, int)
                steps, bad = steps + (x if good else 0), bad + (not good)
                print(r[0], r[1], " ".join(r[2]), f"ok, {x} steps" if good else f"FAILED: {x}", flush=True)
        list(pool.map(one, rows))
    print(f"{len(rows) - bad} of {len(rows)} formulas are the recorded ones, unsatisfiable, with accepted certificates. {steps} steps.")
    sys.exit(bad > 0)
