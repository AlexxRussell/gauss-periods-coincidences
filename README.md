# Coinciding Gauss Periods Modulo a Prime for Five, Six, and Seven Periods

**Author:** Alexander J. D. Russell ([ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460))  
**Date:** 31 December 2026  
**GitHub Release:** [v1.0.0](https://github.com/AlexxRussell/gauss-periods-coincidences/releases/tag/v1.0.0)  
**Zenodo DOI:** [`10.5281/zenodo.25833480`](https://doi.org/10.5281/zenodo.25833480)

## Summary

Resolves Gauss's Analysis residuorum section 251 existence question for e=5,6,7 with explicit prime pairs (17859631,535788931), (1121443,47100607), and (23899,95597) verified by direct coset enumeration and Lean 4.37.1 module mode, and proves an unconditional length-four q^4=1 mod n extension-field collision theorem with index divisibilities (strict prime-field Part 2 infinitude remains open).

## Repository Layout

- `paper/coinciding-gauss-periods.tex` and `paper/coinciding-gauss-periods.pdf`: archival manuscript (31 December 2026).
- `CITATION.cff`, `ZENODO_METADATA.json`, `SHA256SUMS`, `LICENSE`: citation metadata and digests.
- `lean/`: Lean 4.37.1 formalization.
- `verify/`: dual-mode witness verification outputs and replay summary.

## Acknowledgements and Use of Automated Tools

Automated reasoning tools and large language models were used to assist with proof search, computational verification, manuscript preparation, and formalization. All mathematical definitions, arguments, and statements remain the sole responsibility of the author. Every theorem reported as formally verified was independently checked by the unmodified stock Lean 4.37.1 kernel and `leanchecker` using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Licensing

The manuscript and explanatory prose are licensed under CC-BY-4.0. Original verification code and companion data are licensed under the MIT License (see `LICENSE`).
