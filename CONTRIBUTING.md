# Notes for contributors

## The libraries

The proof rests on three Lean libraries, which Lake fetches from GitHub.

| Library | Commit |
|---|---|
| [Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity), a formalization of [BCD] | `bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b` |
| [Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization), a formalization of [AD] | `8ca9642993d5c973521dd67bd441cf3bbee00f1f` |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability), percolation and probability on lattices | `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` |

The references [BCD], [AD] and [DG] are listed in the README. The three libraries prove the theorems from the literature
that are used here, among them those of [AD] on large-scale regularity on the cluster and those of [DG] on the Green function
and the corrector.

Percolation-Rigidity asks for an older commit of Percolation-Cluster-Homogenization. This project uses the commit above for
both. The modules of Percolation-Rigidity which are needed here build against it; the whole of Percolation-Rigidity has not
been built against it.

`RapidDecay/RectangleErgodic.lean` is a port of two files of a newer version of Lattice-Probability (commit `22677ece`).
