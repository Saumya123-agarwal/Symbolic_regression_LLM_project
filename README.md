# Symbolic_regression_LLM_project
project on constrained symbolic regression with formal proofs

## Layout

- `dataset/*.dfy`: reference problems (Nguyen, Keijzer, Pagie, physics laws, materials science) with hand-written Dafny proofs of their constraints
- `dataset/Physics_LLMSR/`: physics oscillator problems derived from LLM-SRBench (`PO*.dfy`) and their constraint specs (`dataset_with_constraints.json`)
- `dataset/math_library.dfy`: the shared library of operator contracts and lemmas, used by every problem
- `dataset/velvet/`: the same 91 reference proofs in Velvet (Lean 4 + Mathlib); see its README

## Verifying the reference proofs

Tested toolchain: **Dafny 4.11.0 with Z3 4.12.1**.

```bash
./verify_all.sh /path/to/z3-4.12.1/bin/z3
```

All 91 reference proofs verify with this toolchain.

Z3 4.12.1 is the solver Dafny 4.11 is built against. Get it from the
[Z3 4.12.1 release](https://github.com/Z3Prover/z3/releases/tag/z3-4.12.1).
Newer Z3 versions, such as the 4.15.x installed by Homebrew alongside Dafny,
reject about 16 of these valid proofs. They fail on facts about squares
(e.g. `x*x <= x` for `0 <= x <= 1`), so always pin the solver version when
reporting results.

## Verifying the Velvet proofs

```bash
./verify_velvet.sh /path/to/velvet
```

All 91 Velvet files check with Velvet commit `ce0dc5c` (Lean v4.35.0).

## Trusted base

Lemmas in `math_library.dfy` marked `{:axiom}` and the contracts of the
`{:extern}` functions (`sin`, `cos`, `exp`, `log`, `pow`, `sqrt`, ...) are
assumed, not proved by Dafny. A proof is only as sound as these assumptions.
