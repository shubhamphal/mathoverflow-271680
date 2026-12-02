# A Complete, Metrizable, Non-Compact Bohr-Compact Abelian Group (MathOverflow 271680)

Self-contained, universe-polymorphic Lean 4 disproof of [MathOverflow question 271680](https://mathoverflow.net/questions/271680) (*"Is an Abelian topological group compact if it is complete and Bohr-compact?"*, posed by Taras Banakh, June 2017), accompanied by a standalone AMS LaTeX paper in `paper/mathoverflow_271680.tex` (`paper/mathoverflow_271680.pdf`).

## Main Results

Equip the countable Boolean product group $G = \prod_{n=0}^{\infty} (\mathbb{Z}/2\mathbb{Z})^{n+1}$ with the translation-invariant supremum normalized block-Hamming metric
$$d(x, y) = \sup_{n \ge 0} \frac{1}{n+1}\bigl|\{i \in \{0, \dots, n\} : x_{n,i} \neq y_{n,i}\}\bigr|.$$

1. **Unconditional universe-polymorphic disproof** (`Mathoverflow271680.mathoverflow_271680`, `Mathoverflow271680.exists_metrizable_bohrCompact_noncompact`): In every universe `Type u`, lifting $(G, d)$ yields a complete, metrizable, non-compact, Bohr-compact Abelian topological group of exponent $2$ whose continuous homomorphisms into any compact Hausdorff topological group $K : \mathrm{Type}\;v$ (in any universe $v$) are automatically continuous for the compact product topology $\tau_{\mathrm{prod}}$ (`continuous_prod_of_continuous_hom`) and hence have compact range (`isCompact_range_of_continuous_hom`).
2. **Self-contained Boolean Pontryagin character separation** (`Mathoverflow271680.exists_continuous_char_ne_one`): In any compact Hausdorff commutative topological group $L$ of exponent $2$, continuous homomorphisms $L \to \{\pm 1\}$ separate points (proved from first principles via reduction to a second-countable compact quotient, Haar convolution, Arzelà–Ascoli, the spectral theorem for compact self-adjoint operators, and simultaneous diagonalization of commuting translation involutions).
3. **Fine topological and dual structure** (`not_isSeparable_ball`, `continuous_circle_char_iff`, `isClosed_vanishingSubgroup`, `vanishingQuotient_connectedSpace`, `vanishingQuotient_minAP`): Every open ball $B_d(1, r)$ ($r > 0$) is non-separable; $(G, d)$ and $(G, \tau_{\mathrm{prod}})$ have identical continuous $\mathbb{T}$-valued characters (showing sharpness of local quasi-convexity in the Chasco–Martín-Peinador–Tarieladze 1999 Mackey theorem); and the quotient $G / G_{\mathrm{van}}$ by the closed vanishing-weight subgroup is connected and minimally almost periodic.

## Repository Layout

- `Mathoverflow271680.lean` — complete 1,932-line self-contained Lean 4 formalization (15 minimal Mathlib imports; zero `sorry`, zero `decide` or `native_decide`, zero `maxHeartbeats` overrides; depends strictly on `[propext, Classical.choice, Quot.sound]`).
- `Challenge.lean`, `Solution.lean`, `comparator.json` — pure-Mathlib 46-line specification and kernel `comparator` configuration for `Mathoverflow271680.mathoverflow_271680` and `Mathoverflow271680.exists_metrizable_bohrCompact_noncompact`.
- `paper/mathoverflow_271680.tex`, `paper/mathoverflow_271680.pdf` — self-contained AMS LaTeX exposition and declaration-level Lean 4 alignment table.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

## Build and Verification

Requires `leanprover/lean4:v4.35.0-rc2` (matching Mathlib `v4.35.0-rc2`):

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

## Authors and License

- **Authors**: Shubham Milind Phal and Gemini (Google DeepMind)
- **Responsible Maintainer**: Shubham Milind Phal
- **License**: Apache License 2.0 (`LICENSE`). Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate).
