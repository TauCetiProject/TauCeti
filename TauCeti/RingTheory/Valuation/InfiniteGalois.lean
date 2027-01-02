/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.Center
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.Algebra.CharP.Frobenius.PowRingHom
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.FieldTheory.Galois.FiniteIndex
import TauCeti.FieldTheory.Normal.FixedField
import TauCeti.RingTheory.Invariant.Basic
import TauCeti.RingTheory.Invariant.Galois
import TauCeti.RingTheory.Invariant.Profinite.Basic
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.Integral.Prufer
import TauCeti.RingTheory.Valuation.LocalizationAtCenter
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Extensions of a valuation subring to an infinite normal extension

Let `L / K` be a normal extension, possibly infinite, and `O` a valuation subring of `K`. This
file shows that `Gal(L/K)` acts transitively on the valuation subrings of `L` lying over `O`
(`ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_normal`). The finite case, for any
finite group whose fixed field is purely inseparable over `K`, is
`ValuationSubring.exists_smul_eq_of_comap_eq`; here no finiteness is assumed, but the whole
automorphism group is needed. A countable dense subgroup `G` of `Gal(ℚ^alg/ℚ)` has fixed field `ℚ`,
but its orbits are countable, while `ℚ^alg` has uncountably many valuation subrings over each
`p`-adic valuation subring of `ℚ`. A group `G` acting on `L` and mapping onto `Gal(L/K)` is
transitive as well (`ValuationSubring.exists_smul_eq_of_comap_eq_of_surjective`).

The stabilizer of `A` in `Gal(L/K)`, its decomposition group, acts on the residue field of `A`. This
file also shows that it maps onto the automorphisms over the residue field of `O`, for `L / K`
normal, in the form of a statement on maps from the residue field of `A` to a domain
(`ValuationSubring.exists_algEquiv_residue_eq`).

## Method

Let `B` be the integral closure of `O` in `L`. Every valuation subring `A` of `L` over `O`
contains `B` and has a centre `P_A` on `B`, a prime lying over the maximal ideal of `O`.

* Two valuation subrings over `O` with the same centre are equal
  (`ValuationSubring.eq_of_comap_eq_of_isCenteredAt`). If `A ≠ A'`, the separation lemma
  `ValuationSubring.exists_mem_nonunits_valuation_eq_one` gives `u`, a nonunit of `A` and a unit
  of `A'`, lying in every valuation subring over `O`; so `u` is integral over `O`, lies in `B`,
  and belongs to `P_A` but not to `P_{A'}`.
* Assume first that `L / K` is Galois. `Gal(L/K)` is profinite, acts continuously on `B` with the
  discrete topology (stabilizers of algebraic elements are open,
  `TauCeti.InfiniteGalois.continuousSMul_integralClosure`), and the invariants of `B` are `O`, since
  `O` is integrally closed in `K` (`TauCeti.Algebra.isInvariant_integralClosure`). Mathlib's
  `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` then moves `P_A` to `P_{A'}`, and the
  first point moves `A` to `A'`.
* For `L / K` normal, `L` is Galois over the fixed field `E` of `Gal(L/K)`, which is purely
  inseparable over `K`. So a valuation subring of `K` has at most one extension to `E`
  (`ValuationSubring.comap_injective_of_isPurelyInseparable`), and the Galois case applies to
  `L / E`.

## Main results

* `ValuationSubring.eq_of_comap_eq_of_isCenteredAt`: the valuation subrings of an algebraic
  extension over `O` are determined by their centres on the integral closure of `O`.
* `ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_normal`: **conjugacy of the
  extensions** under `Gal(L/K)` for a normal extension `L / K` of any degree.
* `ValuationSubring.comap_eq_comap_iff_exists_algEquiv_smul_eq`: the extensions of `O` form one
  orbit.
* `ValuationSubring.exists_smul_eq_of_comap_eq_of_surjective`: the same for a group mapping onto
  `Gal(L/K)`.
* `ValuationSubring.exists_algEquiv_residue_eq`: for `L / K` normal, two maps from the residue
  field of a valuation subring `A` of `L` to a domain that agree on the residues of `A ∩ K` differ
  by an automorphism of `L / K` preserving `A`.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005,
  Theorem 3.2.15, for the conjugacy of the extensions of a valuation to a normal extension.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I, §9, and Chapter II, §9.
-/

public section

open scoped Pointwise

namespace ValuationSubring

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Extensions of a valuation subring are determined by their centres.** Two valuation subrings
of an algebraic extension `L / K` with the same restriction `O` to `K`, centred at the same ideal
of the integral closure of `O` in `L`, are equal. -/
theorem eq_of_comap_eq_of_isCenteredAt [Algebra.IsAlgebraic K L] {O : ValuationSubring K}
    {A A' : ValuationSubring L} (hA : A.comap (algebraMap K L) = O)
    (hA' : A'.comap (algebraMap K L) = O) {P : Ideal (integralClosure O L)}
    (hcA : A.IsCenteredAt P) (hcA' : A'.IsCenteredAt P) : A = A' := by
  by_contra hne
  obtain ⟨u, huA, huA', hu⟩ := exists_mem_nonunits_valuation_eq_one hne (hA.trans hA'.symm)
  -- `u` is integral over `O`, so it is an element `b` of the integral closure
  let b : integralClosure O L := ⟨u, (isIntegral_iff_forall_comap_le O).mpr fun W hW ↦
    hu W (hA ▸ hW)⟩
  have hb : b ∈ P := (hcA.algebraMap_mem_nonunits_iff b).mp huA
  rw [← hcA'.algebraMap_mem_nonunits_iff, mem_nonunits_iff] at hb
  exact hb.ne huA'

/-- The case of a Galois extension in
`ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_normal`. -/
private theorem exists_algEquiv_smul_eq_of_comap_eq_of_isGalois [IsGalois K L]
    {A A' : ValuationSubring L}
    (h : A.comap (algebraMap K L) = A'.comap (algebraMap K L)) :
    ∃ σ : Gal(L/K), σ • A = A' := by
  set O := A.comap (algebraMap K L) with hO
  have hA (b : integralClosure O L) : A.valuation (algebraMap _ L b) ≤ 1 :=
    (A.valuation_le_one_iff _).mpr (algebraMap_integralClosure_mem le_rfl b)
  have hA' (b : integralClosure O L) : A'.valuation (algebraMap _ L b) ≤ 1 :=
    (A'.valuation_le_one_iff _).mpr (algebraMap_integralClosure_mem h.le b)
  have hc := A.isCenteredAt_centerIdeal hA
  have hc' := A'.isCenteredAt_centerIdeal hA'
  have := hc.isPrime
  have := hc'.isPrime
  have hunder : (A.valuation.centerIdeal _ hA).under O =
      (A'.valuation.centerIdeal _ hA').under O :=
    (hc.liesOver_maximalIdeal hO.symm).over.symm.trans (hc'.liesOver_maximalIdeal h.symm).over
  let _ : TopologicalSpace (integralClosure O L) := ⊥
  have : DiscreteTopology (integralClosure O L) := ⟨rfl⟩
  have := TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L
  have := TauCeti.Algebra.isInvariant_integralClosure O K L Gal(L/K)
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Gal(L/K)) _ _ hunder
  refine ⟨σ, eq_of_comap_eq_of_isCenteredAt (comap_algebraMap_pointwise_smul σ A) h.symm
    (hc.smul σ) ?_⟩
  rw [← hσ]
  exact hc'

variable [Normal K L]

/-- **The extensions of a valuation subring to a normal extension are conjugate.** Let `L / K` be
a normal extension, possibly infinite. Two valuation subrings of `L` with the same restriction to
`K` are conjugate under `Gal(L/K)`. -/
theorem exists_algEquiv_smul_eq_of_comap_eq_of_normal {A A' : ValuationSubring L}
    (h : A.comap (algebraMap K L) = A'.comap (algebraMap K L)) :
    ∃ σ : Gal(L/K), σ • A = A' := by
  -- `L` is Galois over the fixed field `E` of `Gal(L/K)`, which is purely inseparable over `K`.
  let E := IntermediateField.fixedField (⊤ : Subgroup Gal(L/K))
  have : IsPurelyInseparable K E := TauCeti.IntermediateField.isPurelyInseparable_fixedField_top K L
  have : Algebra.IsAlgebraic E L := .tower_top (K := K) E
  have hE : A.comap (algebraMap E L) = A'.comap (algebraMap E L) :=
    comap_injective_of_isPurelyInseparable (K := K) <| by
      simpa only [comap_comap, ← IsScalarTower.algebraMap_eq] using h
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_isGalois hE
  refine ⟨σ.restrictScalars K, hσ ▸ ValuationSubring.ext _ _ fun x ↦ ?_⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem]
  rfl

/-- **The extensions of a valuation subring to a normal extension form one orbit.** For a normal
extension `L / K`, possibly infinite, two valuation subrings of `L` have the same restriction to
`K` exactly when they are conjugate under `Gal(L/K)`. -/
theorem comap_eq_comap_iff_exists_algEquiv_smul_eq {A A' : ValuationSubring L} :
    A.comap (algebraMap K L) = A'.comap (algebraMap K L) ↔ ∃ σ : Gal(L/K), σ • A = A' :=
  ⟨exists_algEquiv_smul_eq_of_comap_eq_of_normal,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ (comap_algebraMap_pointwise_smul σ A).symm⟩

/-- **Conjugacy under a group mapping onto the Galois group.** Let `L / K` be normal and `G` a
group acting on `L` by automorphisms fixing `K`, such that every `K`-automorphism of `L` is the
action of an element of `G`. Two valuation subrings of `L` with the same restriction to `K` are
conjugate under `G`. -/
theorem exists_smul_eq_of_comap_eq_of_surjective {G : Type*} [Group G] [MulSemiringAction G L]
    [SMulCommClass G K L] (hG : Function.Surjective (MulSemiringAction.toAlgAut G K L))
    {A A' : ValuationSubring L} (h : A.comap (algebraMap K L) = A'.comap (algebraMap K L)) :
    ∃ g : G, g • A = A' := by
  obtain ⟨σ, rfl⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_normal h
  obtain ⟨g, rfl⟩ := hG σ
  refine ⟨g, ValuationSubring.ext _ _ fun x ↦ ?_⟩
  rw [mem_pointwise_smul_iff_inv_smul_mem, mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    AlgEquiv.smul_def, MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply]

open IsLocalRing in
/-- **Automorphisms of a geometric point of the residue field lift to the decomposition group.**
Let `L / K` be a normal extension, possibly infinite, `A` a valuation subring of `L`, and `ψ₁`,
`ψ₂` two ring maps from the residue field of `A` to a domain `Ω` that agree on the residues of
`A ∩ K`. Then some `g ∈ Gal(L/K)` preserves `A` and satisfies `ψ₁ (res (g x)) = ψ₂ (res x)` for
`x ∈ A`. For instance `ψ₂ = σ ∘ ψ₁` with `σ` an automorphism of `Ω` over the residue field of
`A ∩ K`. -/
theorem exists_algEquiv_residue_eq (A : ValuationSubring L) {Ω : Type*} [CommRing Ω]
    [IsDomain Ω] (ψ₁ ψ₂ : ResidueField A →+* Ω)
    (h : ∀ x (hx : algebraMap K L x ∈ A), ψ₁ (residue A ⟨_, hx⟩) = ψ₂ (residue A ⟨_, hx⟩)) :
    ∃ g : Gal(L/K), ∀ x (hx : x ∈ A), ∃ hgx : g x ∈ A,
      ψ₁ (residue A ⟨g x, hgx⟩) = ψ₂ (residue A ⟨x, hx⟩) := by
  -- On the integral closure `B` of `A ∩ K` in `L` this is the conjugacy of ring maps with the same
  -- restriction to the invariants of `Gal(L/K)`, which are purely inseparable over `K`.
  set O := A.comap (algebraMap K L)
  let B := integralClosure O L
  have hB (b : B) : (b : L) ∈ A := algebraMap_integralClosure_mem le_rfl b
  let ι : B →+* A := (algebraMap B L).codRestrict A hB
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  have := TauCeti.InfiniteGalois.continuousSMul_integralClosure O K L
  have hinv (b : B) (hb : b ∈ FixedPoints.subalgebra O B Gal(L/K)) :
      ψ₁ (residue A (ι b)) = ψ₂ (residue A (ι b)) := by
    -- the invariant `b` has a power `b ^ q ^ n` in `K`
    obtain ⟨q, _⟩ := ExpChar.exists K
    have := TauCeti.IntermediateField.isPurelyInseparable_fixedField_top K L
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem K q
      (⟨b, (IntermediateField.mem_fixedField_iff _ _).mpr fun σ _ ↦ by
        rw [← AlgEquiv.smul_def, ← integralClosure.coe_smul, FixedPoints.mem_subalgebra.mp hb]⟩ :
        IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)))
    have hy' : algebraMap K L y = (ι b ^ q ^ n : A) := by
      have hιb : (ι b : L) = algebraMap B L b := RingHom.codRestrict_apply _ _ _ _
      rw [SubmonoidClass.coe_pow, hιb]
      simpa using congrArg Subtype.val hy
    have : ExpChar L q := expChar_of_injective_algebraMap (algebraMap K L).injective q
    have : ExpChar A q := A.subtype.expChar Subtype.val_injective q
    have key := h y (hy' ▸ (ι b ^ q ^ n).property)
    simp only [hy', Subtype.coe_eta, map_pow] at key
    exact TauCeti.pow_expChar_pow_injective_of_ringHom (ψ₁.comp (residue A)) q n key
  obtain ⟨g, hg⟩ :=
    TauCeti.Algebra.IsInvariant.exists_comp_eq_of_comp_algebraMap_eq_of_compactSpace
      (FixedPoints.subalgebra O B Gal(L/K)) Gal(L/K)
      ((ψ₁.comp (residue A)).comp ι) ((ψ₂.comp (residue A)).comp ι)
      (RingHom.ext fun b ↦ hinv b b.property)
  -- `A` is the localization of `B` at its centre
  have hc := A.isCenteredAt_centerIdeal fun b : B ↦ (A.valuation_le_one_iff _).mpr (hB b)
  have := hc.isPrime
  refine ⟨g, fun x hx ↦ hc.exists_residue_eq_of_forall_algebraMap (τ := (g : L →+* L))
    (fun b ↦ ?_) hx⟩
  have hgb : ((g • b : B) : L) = (g : L →+* L) (algebraMap B L b) := by
    rw [integralClosure.coe_smul, AlgEquiv.smul_def]
    simp
  -- `ι` is by definition the inclusion of `B` in `A`, and `hg` at `b` is the identity of the values
  -- of the two composites, by the definition of composition and of `MulSemiringAction.toRingHom`
  have hgA : (⟨_, hgb ▸ hB (g • b)⟩ : A) = ι (g • b) := Subtype.ext hgb.symm
  exact ⟨hgb ▸ hB (g • b), (congrArg (fun z ↦ ψ₁ (residue A z)) hgA).trans congr($hg b)⟩

end ValuationSubring
