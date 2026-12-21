# Exact infimum of the prefix-code proportion for alphabets with at least as many letters as words, and for five binary words

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/exact-prefix-code-proportion-for-large-alphabets
- **Repository:** https://github.com/mathdiscoveries/exact-prefix-code-proportion-for-large-alphabets
- **License:** Apache-2.0

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **A. Woryna**, *"On the set of uniquely decodable codes with a given sequence of code word lengths"* ([arXiv:1608.08381](https://arxiv.org/abs/1608.08381), [arXiv:1804.02531](https://arxiv.org/abs/1804.02531), [doi:10.1016/j.dam.2018.02.026](https://doi.org/10.1016/j.dam.2018.02.026)) — Background source that poses the problem or supplies definitions used in this formalization (distinct from the companion paper presenting the proof). formula (1) for $. Published/alternate record: https://doi.org/10.1016/j.dam.2018.02.026. Preprint: https://arxiv.org/abs/1804.02531 (arXiv:1804.02531).
- **A. Woryna**, *"On the proportion of prefix codes in the set of three-element codes"* (`https://arxiv.org/abs/2005.00301`, *Discrete Math.* 343 (2020), no. 8, 111939) — Background source settling the three-word case (`xi_{b,3} = 1 - 2/b` for `b >= 3` and `xi_{2,3} = 1/6`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.
