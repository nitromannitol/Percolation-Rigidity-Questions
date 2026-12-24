import Lake
open Lake DSL

package PercolationRigidityQuestions where

/-- Armstrong-Dario on percolation clusters. It is required here because `Percolation-Rigidity` asks for an older
commit; the one below is used for it as well. -/
require «percolation-cluster-homogenization» from git
  "https://github.com/nitromannitol/Percolation-Cluster-Homogenization.git" @ "8ca9642993d5c973521dd67bd441cf3bbee00f1f"

/-- Rigidity of harmonic functions on the cluster (Bou-Rabee, Cooperman and Dario). -/
require «percolation-rigidity» from git
  "https://github.com/nitromannitol/Percolation-Rigidity.git" @ "bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b"

require «lattice-probability» from git
  "https://github.com/nitromannitol/Lattice-Probability.git" @ "7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069"

/-- The planar counting bound (Apache-2.0). -/
require «stationary-harmonic» from git
  "https://github.com/nitromannitol/stationary-harmonic-lean.git" @ "c270326da5623d4fd6b21f8691adde3d8334025e"

abbrev strict : Array LeanOption := #[
  ⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩ ]

/-- Problem 1.4. -/
@[default_target]
lean_lib «IntegerRigidity» where
  globs := #[.andSubmodules `IntegerRigidity]
  leanOptions := strict

/-- Problems 1.5 and 1.6. -/
@[default_target]
lean_lib «RapidDecay» where
  globs := #[.andSubmodules `RapidDecay]
  leanOptions := strict

/-- Problem 1.7 in the plane. -/
@[default_target]
lean_lib «RigidityZeroSets» where
  globs := #[.andSubmodules `RigidityZeroSets]
  leanOptions := strict

/- The comparator pairs, one for each library. Not default targets: each challenge ends in an intentional `sorry`. -/

lean_lib «IntegerRigidityAudit» where
  globs := #[.submodules `IntegerRigidityAudit]
  leanOptions := strict

lean_lib «RapidDecayAudit» where
  globs := #[.submodules `RapidDecayAudit]
  leanOptions := strict

lean_lib «RigidityZeroSetsAudit» where
  globs := #[.submodules `RigidityZeroSetsAudit]
  leanOptions := strict
