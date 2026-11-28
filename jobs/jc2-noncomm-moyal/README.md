# JC2 Noncommutative Algebra, Moyal Quantization & Char-p Obstructions

Contains 25 Lean 4.36.0 theorems (`JC2NoncommutativeMoyal.lean`, zero `sorry`, `-DwarningAsError=true`, standard axioms only) and an exact SymPy verification suite (`verify_moyal_noncomm.py`) establishing:
- Exact Poisson–Jacobian homotopy identities and surjectivity of the Keller–Poisson deformation complex (unconditional formal Moyal quantization of every Keller pair over char 0).
- Exact 2-dicritical Moyal obstruction `B_3(x^(au)y^(av), x^(bu)y^(bv))` factorization and strict non-vanishing for asymmetric corners (`a ≠ b`, `u ≠ v`).
- Characteristic-p Weyl algebra commutator-power identities and centrality of `x^p, y^p` and `φ(x)^p, φ(y)^p`.
- Classical-limit descent (`ħ`-pole elimination): `DC_1` + polynomial Moyal quantization implies `JC_2`.
- 2D symmetric nilpotent Hessian rank-<= 1 obstruction.
