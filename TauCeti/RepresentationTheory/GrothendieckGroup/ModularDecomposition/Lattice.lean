/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Ported from PaperLib (google-deepmind/formal-papers, Apache License 2.0):
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean`
at commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`.
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice

/-!
# DVR Lattice Existence and Brauer–Nesbitt Lattice Invariance

Let $(K, R, k)$ be a modular system consisting of a discrete valuation ring $R$, its fraction field
$K$, and a residue field $k$ equipped with a surjective ring homomorphism $R \to k$ whose kernel is
the maximal ideal $\mathfrak{m}_R$ of $R$. For any finite group $G$, this module establishes:

1. **Existence of $G$-stable full $R$-lattices**: every finite-dimensional $K$-representation of $G$
   contains a $G$-stable full $R$-lattice that is finitely generated and free over $R$ and
   rationalizes equivariantly to the ambient representation.
2. **Brauer–Nesbitt lattice invariance**: any two finitely generated torsion-free
   $R[G]$-representations whose $K$-scalar extensions are equivalent have identical modular
   reduction classes in $G_0(k[G])$.

## Attribution

This file is a port of
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Lattice.lean` from
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0. The three public declarations below keep the source
file's statements verbatim. Their proofs are *not* carried over: on current TauCeti main the
source file's private reduction machinery already exists, in refactored form, as
`TauCeti.reductionK0` and its lattice-independence lemmas in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/StableLattice.lean`, and the
existence of stable full lattices is `TauCeti.exists_isFullLattice_subrepresentation`. The
proofs here are short derivations from those on-main results; see the PR body for the full
declaration-by-declaration reconciliation and drift list.

## Main declarations

- `TauCeti.exists_stableLattice_of_finiteDimensional`
- `TauCeti.asModuleFG`
- `TauCeti.dvr_baseChange_exactK0_eq_of_equiv_baseChange`

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2.
-/

public section

namespace TauCeti

open scoped MonoidAlgebra Pointwise

universe u

/-- A finite-dimensional `F`-representation of `M`, bundled directly in `FGModuleCat F[M]` via
`Representation.asModule`. -/
noncomputable abbrev asModuleFG {F M W : Type u} [CommRing F] [Monoid M] [AddCommGroup W]
    [Module F W] [Module.Finite F W] (ρ : Representation F M W) : FGModuleCat.{u} F[M] :=
  let _ : Module.Finite F[M] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite F F[M] ρ.asModule
  FGModuleCat.of F[M] ρ.asModule

section LatticeExistence

variable {R K G : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Monoid G] [Finite G]

/-- **Existence of full $G$-stable $R$-lattices.** Every finite-dimensional $K$-representation of a
finite group $G$ contains a $G$-stable full $R$-lattice (constructed as the $R$-span of the
$G$-orbits of a finite $K$-basis), which is finitely generated and free over $R$ and whose
$K$-scalar extension is equivariantly isomorphic to the original representation.

On main, the lattice itself is `TauCeti.exists_isFullLattice_subrepresentation`; the remaining
conclusions are the finiteness and freeness of a lattice over a principal ideal ring and the
rationalization equivalence `Subrepresentation.rationalizationEquiv`. The source states this
over a discrete valuation ring for a group; the proof needs only a principal ideal ring and a
monoid, so it is stated at that generality here (a discrete valuation ring is a principal ideal
ring, so downstream consumers over a DVR, such as the decomposition-map port, are unaffected). -/
theorem exists_stableLattice_of_finiteDimensional {V : Type u} [AddCommGroup V] [Module R V]
    [Module K V] [IsScalarTower R K V] [FiniteDimensional K V] (ρ : Representation K G V) :
    ∃ L : Subrepresentation (Representation.restrictScalars R ρ),
      L.toSubmodule.IsLattice K ∧ Module.Finite R L.toSubmodule ∧
      Module.Free R L.toSubmodule ∧
      Nonempty ((Representation.baseChange K L.toRepresentation).Equiv ρ) := by
  obtain ⟨L, hL⟩ := exists_isFullLattice_subrepresentation (O := R) (G := G) K ρ
  have hfull : L.toSubmodule.IsFullLattice K := hL
  have hfin : Module.Finite R L.toSubmodule := Submodule.IsLattice.finite K L.toSubmodule
  have hfree : Module.Free R L.toSubmodule := Submodule.IsLattice.free K L.toSubmodule
  exact ⟨L, hL.toIsLattice, hfin, hfree, ⟨L.rationalizationEquiv⟩⟩

end LatticeExistence

section BrauerNesbitt

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Monoid G]

/-- **Brauer–Nesbitt lattice invariance over a discrete valuation ring.** Let $R$ be a discrete
valuation ring with fraction field $K$ and residue field $k$ such that $R \to k$ is surjective with
kernel $\mathfrak{m}_R$. Any two finitely generated torsion-free $R$-representations of $G$ whose
$K$-scalar extensions are equivalent have equal modular reduction classes in $G_0(k[G])$.

The statement is the source file's, for a general residue field $k$; on main the special case
$k = $ `IsLocalRing.ResidueField R` is
`TauCeti.reductionK0_residueField_eq_of_nonempty_equiv_baseChange`. The proof here follows the
same route through the on-main `TauCeti.reductionK0_eq_of_pow_smul_le`, which is stated for a
general $k$ with kernel a principal ideal $(\varpi)$. The conclusion is stated with
`TauCeti.asModuleFG`, which agrees with `TauCeti.reductionK0` by `TauCeti.reductionK0_def`. -/
theorem dvr_baseChange_exactK0_eq_of_equiv_baseChange
    (hπ_surj : Function.Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁] [Module.Finite R L₁]
    [Module.IsTorsionFree R L₁] [AddCommGroup L₂] [Module R L₂] [Module.Finite R L₂]
    [Module.IsTorsionFree R L₂]
    {ρ₁ : Representation R G L₁} {ρ₂ : Representation R G L₂}
    (e : (Representation.baseChange K ρ₁).Equiv
      (Representation.baseChange K ρ₂)) :
    (ExactK0.of (asModuleFG (Representation.baseChange k ρ₁)) :
        ExactK0 (finiteModulesExactStructure k[G])) =
      ExactK0.of (asModuleFG (Representation.baseChange k ρ₂)) := by
  -- Clear denominators: `f' ∘ f` and `f ∘ f'` are multiplication by some `s ≠ 0`.
  obtain ⟨f, f', s, hf'f, hff'⟩ := e.exists_intertwiningMap_comp_eq_smul (nonZeroDivisors R)
    (fun c ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero c))
    (fun c ↦ .of_ne_zero (nonZeroDivisors.coe_ne_zero c))
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨n, u, hs⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.coe_ne_zero s) hϖ
  have hker : RingHom.ker (algebraMap R k) = Ideal.span {ϖ} := by
    rw [hπ_ker, hϖ.maximalIdeal_eq]
  have hf : Function.Injective f := fun v w hvw ↦
    IsSMulRegular.of_ne_zero (M := L₁) (nonZeroDivisors.coe_ne_zero s) <| by
      simp only [← hf'f, hvw]
  -- The image of `f` contains `ϖⁿ L₂`, so it is joined to `L₂` by a chain of lattices.
  have hle : ϖ ^ n • (⊤ : Subrepresentation ρ₂).toSubmodule ≤ f.range.toSubmodule := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hw
    refine ⟨f' ((u⁻¹ : Rˣ) • x), ?_⟩
    simp [hff', hs, mul_comm (u : R), mul_smul, ← Units.smul_def]
  let eρ : ρ₁.Equiv f.range.toRepresentation :=
    .mk (LinearEquiv.ofInjective f.toLinearMap hf) fun g ↦
      LinearMap.ext fun v ↦ Subtype.ext <| by
        change f (ρ₁ g v) = ρ₂ g (f v)
        exact f.isIntertwining _ _ g v
  let eσ : (⊤ : Subrepresentation ρ₂).toRepresentation.Equiv ρ₂ :=
    .mk Submodule.topEquiv fun g ↦ rfl
  have key : reductionK0 k ρ₁ = reductionK0 k ρ₂ :=
    (reductionK0_congr k eρ).trans <|
      (reductionK0_eq_of_pow_smul_le k hπ_surj hker (.of_ne_zero hϖ.ne_zero) n le_top hle).trans
        (reductionK0_congr k eσ)
  rwa [reductionK0_def, reductionK0_def] at key

end BrauerNesbitt

end TauCeti
