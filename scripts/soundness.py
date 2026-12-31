#!/usr/bin/env python3
"""Soundness regressions: usage scripts/soundness.py [seconds, default 30] [file] [--total|--ref|--nocert]
Each line of the file is `label | input`. E, N: the verdict must be the label or a refusal
(unsupported, outside the class, no answer, time limit); the opposite verdict is WRONG.
M, REJECT (also RE): any verdict `elementary` / `not elementary` on the first answer line is WRONG.
Exit status 1 when there is a WRONG line.
(a273) The return code of `rtb` is read: 0, or 2 for an input that does not parse (a refusal);
any other value, or the time limit aside, is reported as CRASH and counted (exit status 1); the
grade line `[grade: …]` that ends an answer with a verdict is not a verdict line and is not read."""
import subprocess, sys, time, os
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
flags = [a for a in sys.argv[1:] if a.startswith("--")]
args = [a for a in sys.argv[1:] if not a.startswith("--")]
lim = float(args[0]) if args else 30.0
path = args[1] if len(args) > 1 else "tests/soundness.txt"
R = os.environ.get("RTB_BIN", ".lake/build/bin/rtb")
VERDICTS = (("not elementary", "N"), ("elementary", "E"), ("outside the class", "OUTSIDE"),
            ("no answer", "NOANS"), ("unsupported", "REJECT"), ("parse error", "REJECT"))


def verdict(out):
    for l in out.splitlines():
        if not l.startswith("  ") or l.startswith("   "):
            continue
        t = l[2:]
        for w, v in VERDICTS:
            if t.startswith(w) and (len(t) == len(w) or not t[len(w)].isalpha()):
                return v
    return "REJECT"


n = wrong = answered = crash = 0
for line in open(path):
    line = line.rstrip("\n")
    if not line.strip() or line.startswith("#") or " | " not in line:
        continue
    lab, f = line.split(" | ", 1)
    lab = lab.strip()
    n += 1
    t0 = time.time()
    try:
        pr = subprocess.run([R] + flags + [f], capture_output=True, text=True, timeout=lim)
        got = verdict(pr.stdout)
        if pr.returncode not in (0, 2) or (pr.returncode == 2 and "parse error" not in pr.stdout):
            crash += 1
            print(f"CRASH    {lab:6s} return code {pr.returncode}  {f}", flush=True)
    except subprocess.TimeoutExpired:
        got = "TIMEOUT"
    dt = time.time() - t0
    if lab in ("E", "N"):
        bad = got in ("E", "N") and got != lab
        answered += got == lab
    else:
        bad = got in ("E", "N")
        answered += not bad
    wrong += bad
    print(f"{'WRONG' if bad else 'ok':8s} {lab:6s} {got:8s} {dt:7.3f}s  {f}", flush=True)
print(f"vectors {n}, wrong {wrong}, as labelled or refused where no verdict exists {answered}, "
      f"correct verdicts refused {n - wrong - answered}, crashes {crash}")
sys.exit(1 if wrong or crash else 0)
