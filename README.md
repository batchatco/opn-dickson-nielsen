# An Improved Doubly-Exponential Upper Bound for Odd Perfect Numbers

[![Verify Proofs](https://github.com/batchatco/opn-dickson-nielsen/actions/workflows/verify.yml/badge.svg)](https://github.com/batchatco/opn-dickson-nielsen/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24949093.svg)](https://doi.org/10.5281/zenodo.24949093)

**Author:** Bradley Arthur Taylor  
**Manuscript (v1.0.0):** [Zenodo Preprint v1.0.0 (DOI: 10.5281/zenodo.24949094)](https://zenodo.org/records/24949094) · [All versions (Concept DOI: 10.5281/zenodo.24949093)](https://doi.org/10.5281/zenodo.24949093) · [local PDF](paper/main.pdf) ([`paper/main.tex`](paper/main.tex))

## Main Theorem

Let $N$ be an odd perfect number ($\sigma(N) = 2N$, $N$ odd) with $k = \omega(N)$ distinct prime factors. Then unconditionally
$$N < 2^{\frac{7}{8} \cdot 4^k} = 2^{7 \cdot 2^{2k - 3}} \qquad \bigl(\text{equivalently, } N^8 < 2^{7 \cdot 4^k}\bigr).$$

This reduces the leading constant $1$ in the published bounds $2^{4^k}$ (Nielsen 2003), $2^{4^k - 2^k}$ (Chen–Tang 2014), and $2^{(2^k - 1)^2}$ (Nielsen 2015) unconditionally down to $\frac{7}{8}$. It strictly improves Nielsen's (2015) bound $2^{(2^k - 1)^2}$ for every $k \ge 4$, saving $129{,}025$ binary digits already at the known minimum $k = \omega(N) \ge 10$. (Note: Stone 2024 proved sharper first-stage product bounds and announced a forthcoming bound on $N$ in a planned Part IV not yet published.)

| Reference | Upper bound on $N$ | $\log_2(\text{bound})$ | At $k = 10$ |
| :--- | :--- | :--- | ---: |
| Dickson (1913) | Finite (ineffective) | — | — |
| Pomerance (1977) | $(4k)^{(4k)^{2^{k^2}}}$ | $(4k)^{2^{k^2}} \log_2(4k)$ | — |
| Heath-Brown (1994) | $4^{4^k}$ | $2 \cdot 4^k$ | $2{,}097{,}152$ |
| Cook (1999) | $195^{4^k / 7}$ | $(\frac{\log_2 195}{7}) \cdot 4^k$ | $\approx 1{,}139{,}561$ |
| Nielsen (2003) | $2^{4^k}$ | $4^k$ | $1{,}048{,}576$ |
| Chen–Tang (2014) | $2^{4^k - 2^k}$ | $4^k - 2^k$ | $1{,}047{,}552$ |
| Nielsen (2015) | $2^{(2^k - 1)^2}$ | $4^k - 2^{k+1} + 1$ | $1{,}046{,}529$ |
| **This work (2026)** | $\mathbf{2^{\frac{7}{8} \cdot 4^k} = 2^{7 \cdot 2^{2k - 3}}}$ | $\mathbf{\frac{7}{8} \cdot 4^k}$ | **$917{,}504$** |

## Proof Highlights

The proof is completely elementary (zero calculus, zero logarithms, zero external lower bounds on $\omega(N)$ or small prime factors), building on the Cook–Heath-Brown–Nielsen alternating induction with two new ingredients driving the $7/8$ saving:

1. **Self-contained pure-$\mathbb{N}$ crossing & alternating machinery (`lean/PhaseAmplification.lean` & `lean/DicksonNielsen.lean`, after Cook 1999, Heath-Brown 1994, and Nielsen 2003, 2015):** Logarithm-free proofs of Nielsen's Fermat-sequence crossing bound (2015, Lemmas 1.2 & 1.4) and the alternating Down/Up state machine with parity non-equality (2015, Lemma 1.5), reaching a Final Up-Phase $(T_*, D_*, \emptyset)$ with $s = |D_*| \ge 1$ and $A_* < 2^{2^{2k - s}}$.
2. **New Ingredient 1 — Universal Two-Prime-Power Squeeze (`lean/PrimePowerSqueeze.lean`):** Paired direct and dual odd-parity congruences modulo $p^{a - t}$ for an arbitrary factorization $N = M_{\mathrm{small}} p^a Q^E$ yield four explicit sub-quadratic upper bounds on $N^2$.
3. **New Ingredient 2 — Final-Up Unimodal Closure (`lean/DicksonNielsen.lean`):** Stopping two components early and combining the four squeeze outcomes with pure-integer unimodal endpoint bounds ($\alpha = 1/2$ and $\alpha = 2/7$) and an exact rational telescoping ratio bound $\prod_{p \in L} \frac{y_p}{y_p - 1} < \frac{100}{91} < \frac{11}{10}$ proves $N^2 < A_*^{7 \cdot 2^{s-2}} < 2^{7 \cdot 2^{2k - 2}}$.

## Formal Verification in Pure Lean 4

The entire theorem—starting from literal definitions of `IsPrime`, `sigma`, `IsOddPerfect`, `primeFactors`, and `omega`, and proving Euler's theorem and $\omega(N) \ge 3$ from scratch—is machine-checked end-to-end in **pure Lean 4** (`v4.36.0`, core and `Init` only, **zero Mathlib**, zero external dependencies, zero `sorry`, zero `native_decide`):

| File | Lines | Contents |
| :--- | ---: | :--- |
| [`lean/Foundation.lean`](lean/Foundation.lean) | 1,046 | Primality, $\sigma(n)$, canonical prime factorization, Euler's theorem, $\omega(N) \ge 3$ |
| [`lean/PhaseAmplification.lean`](lean/PhaseAmplification.lean) | 689 | Pure-$\mathbb{N}$ weighted AM–GM, multiplicative Abel summation, Lemma 1 (`phase_amplification_le_B`) |
| [`lean/PrimePowerSqueeze.lean`](lean/PrimePowerSqueeze.lean) | 621 | Paired direct + dual odd-parity congruences, Lemma 2 (`prime_power_squeeze`) |
| [`lean/DicksonNielsen.lean`](lean/DicksonNielsen.lean) | 2,494 | Telescoping ratio bound, unimodal bounds, alternating state machine, `dickson_nielsen_seven_eighths`, `dickson_nielsen_pow8` |
| [`lean/AxiomAudit.lean`](lean/AxiomAudit.lean) | 69 | Machine-enforced `Lean.collectAxioms` audit of all 27 key declarations |

### Reproduce Locally

```bash
# 1. Build and audit the pure Lean 4 formalization (zero Mathlib)
cd lean
lake build
lake env lean AxiomAudit.lean

# 2. Run the zero-float exact rational & integer verifier
cd ..
python3 src/verify_dickson_nielsen.py --self-test --table
```

Expected output of `lake env lean AxiomAudit.lean`:
```text
AxiomAudit PASSED: all 27 declarations depend strictly on [propext, Classical.choice, Quot.sound].
```

## Citation

```bibtex
@misc{Taylor2026OPNDicksonNielsen,
  author       = {Taylor, Bradley Arthur},
  title        = {An Improved Doubly-Exponential Upper Bound for Odd Perfect Numbers},
  month        = dec,
  year         = 2026,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.24949093},
  url          = {https://doi.org/10.5281/zenodo.24949093}
}
```

## AI-Assistance Disclosure

Large-language-model AI coding and mathematical research assistants were used extensively in this work to explore proof strategies, refine the pure-integer arguments, formalize the Lean 4 proof, write the exact-rational numerical checker, audit edge cases, and draft and edit the manuscript. The main theorem (including Euler's theorem, $\omega(N) \ge 3$, and all intermediate lemmas) is formally proved end-to-end in Lean 4 (`lean/AxiomAudit.lean`), all exact rational and integer thresholds are independently verified by `src/verify_dickson_nielsen.py`, external citations were checked against primary sources, and the author takes full responsibility for the mathematical correctness of the work.

## License

MIT License — see [`LICENSE`](LICENSE).
