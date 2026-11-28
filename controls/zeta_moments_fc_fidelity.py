#!/usr/bin/env python3
"""Statement fidelity for ZetaMomentsFC/{Main,Ingham}.lean against formal-conjectures.

    python3 -I controls/zeta_moments_fc_fidelity.py FC_CHECKOUT [--self-test] [--only k1|ingham_r1|all]

FC_CHECKOUT is a checkout of google-deepmind/formal-conjectures at PIN (the script refuses another commit).
Compares, after whitespace normalisation,
  * `Main.lean`: `moment`, `moment_isEquiv₁` (up to `:= by`), `namespace RiemannZetaMoments`, `open` lines;
  * `Ingham.lean` (`--only all`, default): `moment_isEquiv₂` (up to `:= by`), `namespace RiemannZetaMoments`, `open` lines;
  * `Ingham.lean` (`--only ingham_r1`, intermediate rungs before hypothesis removal): `namespace`, `open` lines, and
    the conclusion type of `moment_isEquiv₂_of_hypotheses` (between the final `:` and `:= by`) against the conclusion
    type of `moment_isEquiv₂` in formal-conjectures.
Exit 0 iff every item in the selected target is equal. --self-test mutates one token in each checked item and requires
the set of caught items to equal the set of planted items (set comparison, never count).
"""
import pathlib, re, subprocess, sys

PIN = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
HERE = pathlib.Path(__file__).resolve().parent.parent
FC = "FormalConjectures/Paper/RiemannZetaMoments.lean"

# item = (name, our_relpath, our_keyword, fc_keyword, mode, mutation (old, new))
# mode in {"full", "stmt", "conclusion"}
K1_ITEMS = [
    ("moment", "ZetaMomentsFC/Main.lean", "noncomputable def moment ", "noncomputable def moment ", "full",
     ("2 * k", "2 + k")),
    ("moment_isEquiv1", "ZetaMomentsFC/Main.lean", "theorem moment_isEquiv₁ ", "theorem moment_isEquiv₁ ", "stmt",
     ("moment 1", "moment 2")),
    ("namespace", "ZetaMomentsFC/Main.lean", "namespace RiemannZetaMoments", "namespace RiemannZetaMoments", "full",
     ("RiemannZetaMoments", "RiemannZetaMoment")),
    ("open", "ZetaMomentsFC/Main.lean", "open Complex Filter Real", "open Complex Filter Real", "full",
     ("open scoped Asymptotics Nat", "open scoped Asymptotics")),
]

TARGETS = {
    "k1": K1_ITEMS,
    "ingham_r1": K1_ITEMS + [
        ("ingham_conclusion", "ZetaMomentsFC/Ingham.lean", "theorem moment_isEquiv₂_of_", "theorem moment_isEquiv₂ ",
         "conclusion", ("2 * π ^ 2", "4 * π ^ 2")),
        ("ingham_namespace", "ZetaMomentsFC/Ingham.lean", "namespace RiemannZetaMoments",
         "namespace RiemannZetaMoments", "full", ("RiemannZetaMoments", "RiemannZetaMoment")),
        ("ingham_open", "ZetaMomentsFC/Ingham.lean", "open Complex Filter Real", "open Complex Filter Real", "full",
         ("open scoped Asymptotics Nat", "open scoped Asymptotics")),
    ],
    "all": K1_ITEMS + [
        ("moment_isEquiv2", "ZetaMomentsFC/Ingham.lean", "theorem moment_isEquiv₂ ", "theorem moment_isEquiv₂ ", "stmt",
         ("2 * π ^ 2", "4 * π ^ 2")),
        ("ingham_namespace", "ZetaMomentsFC/Ingham.lean", "namespace RiemannZetaMoments",
         "namespace RiemannZetaMoments", "full", ("RiemannZetaMoments", "RiemannZetaMoment")),
        ("ingham_open", "ZetaMomentsFC/Ingham.lean", "open Complex Filter Real", "open Complex Filter Real", "full",
         ("open scoped Asymptotics Nat", "open scoped Asymptotics")),
    ],
}


def extract(text, keyword, mode):
    i = text.find(keyword)
    if i < 0:
        return None
    rest = text[i:]
    end = re.search(r"\n\s*\n", rest)  # a declaration ends at the first blank line
    body = rest[: end.start()] if end else rest
    if mode in ("stmt", "conclusion"):
        if ":= by" not in body:
            return None
        body = body.split(":= by")[0]
    if mode == "conclusion":
        if ":" not in body:
            return None
        body = body.rsplit(":", 1)[1]
    return " ".join(body.split())


def compare(ours_texts, fc_text, items):
    bad = set()
    for name, rel, okw, fkw, mode, _ in items:
        a = extract(ours_texts[rel], okw, mode)
        b = extract(fc_text, fkw, mode)
        ok = a is not None and b is not None and a == b
        print(f"{'EQUAL' if ok else 'DIFFERENT'}  {name}")
        if not ok:
            bad.add(name)
    return bad


def main():
    args = sys.argv[1:]
    fc = pathlib.Path(args[0])
    target = args[args.index("--only") + 1] if "--only" in args else "all"
    if target not in TARGETS:
        print(f"FAIL: unknown --only target {target!r}, want one of {sorted(TARGETS)}")
        return 1
    items = TARGETS[target]
    head = subprocess.run(["git", "-C", str(fc), "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    if head != PIN:
        print(f"FAIL: formal-conjectures checkout is at {head}, want {PIN}")
        return 1
    fc_text = (fc / FC).read_text()
    rels = sorted({rel for _, rel, *_ in items})
    missing = [r for r in rels if not (HERE / r).exists()]
    if missing:
        print(f"FAIL: missing local file(s): {missing}")
        return 1
    ours_texts = {r: (HERE / r).read_text() for r in rels}
    bad = compare(ours_texts, fc_text, items)
    if "--self-test" in args:
        caught = set()
        for name, rel, okw, _, _, (old, new) in items:
            ours = ours_texts[rel]
            i = ours.find(okw)
            m_end = re.search(r"\n\s*\n", ours[i:]) if i >= 0 else None
            j = i + m_end.start() if (i >= 0 and m_end) else len(ours)
            seg = ours[i:j] if i >= 0 else ""
            m = seg.replace(old, new, 1)
            if i < 0 or m == seg:
                print(f"SELF-TEST BROKEN: no mutation site in {name} ({rel})")
                return 1
            print(f"-- plant {name} ({rel}): {old!r} -> {new!r}")
            mutated = {**ours_texts, rel: ours[:i] + m + ours[j:]}
            if name in compare(mutated, fc_text, items):
                caught.add(name)
        want = {n for n, *_ in items}
        print(f"self-test ({target}): caught {sorted(caught)} want {sorted(want)}")
        if caught != want:
            print("FAIL: self-test")
            return 1
    print("FAIL" if bad else f"PASS ({target}): every item equal to formal-conjectures " + PIN[:8])
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
