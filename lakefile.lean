import Lake
open Lake DSL

package RapidDecay where

/-- Armstrong-Dario on percolation clusters. It is required here because `Percolation-Rigidity` asks for an older
commit; the one below is used for it as well. -/
require «percolation-cluster-homogenization» from git
  "https://github.com/nitromannitol/Percolation-Cluster-Homogenization.git" @ "8ca9642993d5c973521dd67bd441cf3bbee00f1f"

/-- Rigidity of harmonic functions on the cluster (Bou-Rabee, Cooperman and Dario). -/
require «percolation-rigidity» from git
  "https://github.com/nitromannitol/Percolation-Rigidity.git" @ "bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b"

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩ ]

@[default_target]
lean_lib «RapidDecay» where
  globs := #[.andSubmodules `RapidDecay]
  leanOptions := strict

/-- The comparator pair. Not a default target: the challenge ends in an intentional `sorry`. -/
lean_lib «RapidDecayAudit» where
  globs := #[.submodules `RapidDecayAudit]
  leanOptions := strict
