# ERDOS-64 Wave 25 Batch — Agent 2 (W25A2)

Zero-float C++17 verifier for the $\mathrm{PSL}(2,17)$ ($G_{8160}$) and $\mathrm{PSL}(2,19)$ ($G_{11400}$) cubic $g=7, C_8, C_{16}$-free counterexamples refuting Cert C1 ($2 N_\theta \le N_7 + 14 N_9$) and Cert C4 ($N_\theta \le N_7 + 5 N_9$) while hitting exact equality on Cert C2 ($N_\theta \le N_7 + 6 N_9$).

```bash
g++ -O3 -std=c++17 verify_w25a2_hall.cpp -o verify_w25a2_hall && ./verify_w25a2_hall
```
