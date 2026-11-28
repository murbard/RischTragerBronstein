#!/usr/bin/env python3
# differential test: x^m (a + b x^n)^(j/n) against Chebyshev's criterion
import subprocess, sys, random, itertools
from fractions import Fraction
from concurrent.futures import ThreadPoolExecutor
R = ".lake/build/bin/rtb"
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
N = int(sys.argv[2]) if len(sys.argv) > 2 else 200
strict = "--total" in sys.argv
cases = []
for _ in range(N):
    n = random.choice([2, 3, 4, 5, 6])
    k = random.choice([n, n, 2 * n]) if n <= 3 else n
    m = random.randint(-4, 4)
    j = random.choice([x for x in range(-(n - 1), n) if x != 0])
    a = random.choice([1, -1, 2, 3]); b = random.choice([1, -1, 2])
    if a < 0 and b < 0: b = -b
    p = Fraction(j, n)
    exp_el = ((Fraction(m + 1, k)).denominator == 1) or ((Fraction(m + 1, k) + p).denominator == 1)
    rad = f"{b if b != 1 else ''}{'*' if b not in (1,) else ''}x^{k}{'+' if a > 0 else '-'}{abs(a)}"
    rad = rad.replace("-1*x", "-x")
    root = f"sqrt({rad})" if n == 2 else f"root({rad}, {n})"
    xm = "" if m == 0 else (f"x^{m} " if m > 0 else f"1/x^{-m} ")
    f = (xm + (root if j > 0 else f"1/{root}")) if abs(j) == 1 else (xm + (f"{root}^{j}" if j > 0 else f"1/{root}^{-j}"))
    cases.append((f, "E" if exp_el else "N"))
def run(c):
    f, want = c
    try:
        out = subprocess.run([R] + (["--total"] if strict else []) + [f], capture_output=True, text=True, timeout=25).stdout
    except subprocess.TimeoutExpired:
        return (f, want, "TIMEOUT", False)
    if "outside the class" in out: got = "OUTSIDE"
    elif "not elementary" in out: got = "N"
    elif "elementary" in out: got = "E"
    elif "no answer" in out: got = "NOANS"
    else: got = "REJECT:" + out.strip().split("\n")[-1][:60]
    return (f, want, got, "[certified" in out)
with ThreadPoolExecutor(4) as ex:
    res = list(ex.map(run, cases))
ok = sum(1 for r in res if r[2] == r[1]); wrong = [r for r in res if r[2] in ("E", "N") and r[2] != r[1]]
other = [r for r in res if r[2] not in ("E", "N")]
cert = sum(1 for r in res if r[2] == r[1] and r[3])
print(f"cases {len(res)}, correct {ok} (certified {cert}), WRONG {len(wrong)}, no answer {len(other)}")
for r in wrong: print("WRONG", r)
for r in sorted(set(other))[:40]: print("  ", r[2], "|", r[1], "|", r[0])
