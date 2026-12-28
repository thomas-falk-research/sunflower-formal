# Sunflower research session archive

These are historical research packages from the session that led to the 18-point exceptional-link results. The active proof and continuation instructions live on [research/mean42-global](https://github.com/thomas-falk-research/sunflower-formal/tree/research/mean42-global/research/mean42). This archive branch forks at proof commit `0aba9727cc90a162da0050a9fa27a80c62134789`. It is separate so a branch-specific shallow clone can skip the historical data.

## Original packages

The nine original ZIPs are preserved byte for byte, including intentional overlap where later experiments depend on earlier ones. Each includes its own README and checksum manifest.

| File | Contents |
|---|---|
| [sunflower-lab.zip](sunflower-lab.zip) | First experiments with latent reasoning and weighted root constraints |
| [sunflower-search.zip](sunflower-search.zip) | Held-out hidden-state and token search comparison, model outputs and arrays |
| [transfer48.zip](transfer48.zip) | Structural transfer proof for the weighted mean bound of 48 |
| [descent68.zip](descent68.zip) | Link descent search, certificates and unresolved obligations |
| [coverage21.zip](coverage21.zip) | Coverage work on 21-member cores |
| [coverage22.zip](coverage22.zip) | Admissible 22-member families and reductions |
| [multiplicity-three.zip](multiplicity-three.zip) | Exclusion of multiplicity three in the admissible 22-member problem |
| [multiplicity-four.zip](multiplicity-four.zip) | Residual multiplicity-four reductions |
| [sunflower-research-review.zip](sunflower-research-review.zip) | Research review, parity argument and the earlier multiplicity-four package |

## Supplementary records

- [development.zip](development.zip) preserves additional exploratory programs, temporary proof variants, local solver data and logs, including failed experiments. Some scripts depend on historical directory layouts. These are historical records outside the current proof build.
- [descent-tables.zip](descent-tables.zip) preserves the seven intermediate text tables from the local descent run.

The snapshot excludes tool installations, third-party model downloads, external article collections, machine configuration, rebuildable compiled objects and caches. Original packages may contain model checkpoints. Inspect historical programs before use and avoid deserializing untrusted model or pickle files.

## Integrity

Run `python3 verify.py` from this directory. It checks the archive set against [SHA256SUMS](SHA256SUMS), reads every member to check CRCs, checks internal SHA-256 manifests and compares the nested multiplicity-four ZIP against its standalone copy. File integrity and formal proof status are separate. These historical snapshots have not all been rebuilt at handoff. Use the active branch for current statements and its documented Coq checks.
