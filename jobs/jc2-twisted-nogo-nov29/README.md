# JC2 Twisted-Keller No-Go & Dimensional/Characteristic Dichotomy

Kernel-checked Lean 4.36.0 formalization (zero `sorry`, standard axioms only,
`-DwarningAsError=true`) of:
- `keller_x_dvd_char_obstruction`: Universal modular obstruction in arbitrary characteristic.
- `keller_x_dvd_eq_linear`: Universal 2D `x`-divisible Keller no-go in characteristic 0.
- `keller_monomial_twist_no_go`: Complete collapse of 2D monomial-twist Keller maps `P ∈ K[x, x^m y]`.
- `keller_monomial_curve_no_go`: Universal no-go for monomial-curve level sets `P = f(x^r y^s)`.
- `alpoge_3d_keller_and_collision` & `mondello_char2_keller_and_collision`: Sharpness witnesses in 3D (char 0) and 2D (char 2).
