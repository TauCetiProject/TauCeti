/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Decomposition
public import TauCeti.RepresentationTheory.GKModule.InfinitesimalCharacter
import TauCeti.Algebra.Algebra.Hom.KerProd
import TauCeti.Order.CompactlyGenerated
import TauCeti.RepresentationTheory.Admissible.Quotient

/-!
# `Z`-finiteness of Harish-Chandra modules

Let `M` be a Harish-Chandra module: an admissible `(𝔤, K)`-module generated over `𝔤` by a finite
set. If the action of `K` commutes with that of the centre `Z = Z(U(𝔤))`, as it does when `Ad(K)`
fixes `Z`, then the annihilator of `M` in `Z` has finite codimension. So one ideal of finite
codimension kills all of `M`, which is stronger than each vector being killed by such an ideal.

The generators lie in a finite-dimensional `K`-stable subspace `W`. A central element `z` restricts
to an element of `Hom_K(W, M)`, which is finite-dimensional because `M` is admissible, and `z` kills
`M` as soon as it kills `W`, because `W` generates `M`. So `Z / Ann(M)` embeds in `Hom_K(W, M)`.

Over an algebraically closed field, `Z / Ann(M)` is a finite-dimensional algebra, and a product of
finitely many of its maximal ideals is zero. Each is the kernel of a character of `Z`, so `M` is the
direct sum of its generalized eigenspaces for the centre, and only finitely many are nonzero.

Finite generation cannot be dropped: a direct sum of infinitely many modules with distinct
infinitesimal characters and disjoint `K`-types can be admissible.

## Main statements

* `TauCeti.GKModule.IsHarishChandraModule.finiteDimensional_quotient_ker_centralAction`: the
  annihilator of a Harish-Chandra module in the centre has finite codimension.
* `TauCeti.GKModule.IsHarishChandraModule.exists_multiset_prod_ker_centralAction_eq_zero`: over an
  algebraically closed field, a finite product of kernels of characters of the centre kills a
  Harish-Chandra module.
* `TauCeti.GKModule.IsHarishChandraModule.isInternal_generalizedCharacter`,
  `TauCeti.GKModule.IsHarishChandraModule.finite_setOf_generalizedCharacter_ne_bot`: over an
  algebraically closed field, a Harish-Chandra module is the direct sum of its generalized
  eigenspaces for the centre, finitely many of which are nonzero.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
-/

public section

namespace TauCeti.UniversalEnvelopingAlgebra

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
  [LieRingModule L V] [LieModule R L V]

/-- A central element that kills a generating set of a Lie module acts by zero. -/
theorem centralAction_eq_zero_of_lieSpan_eq_top {S : Set V} (hS : LieSubmodule.lieSpan R L S = ⊤)
    {z : Subalgebra.center R (UniversalEnvelopingAlgebra R L)}
    (hz : ∀ v ∈ S, centralAction R L V z v = 0) : centralAction R L V z = 0 := by
  ext v
  simpa using representation_eq_smul_of_mem_center_of_lieSpan_eq_top R L V z.property (c := 0)
    (fun v hv ↦ by simpa using hz v hv) hS v

end TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.GKModule

open Representation _root_.TauCeti.UniversalEnvelopingAlgebra

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [Monoid K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad] {V : Type*} [AddCommGroup V] [Module k V]
  [LieRingModule 𝔤 V] [LieModule k 𝔤 V] {M : GKModule Ad V}

local notation "Z" => Subalgebra.center k (UniversalEnvelopingAlgebra k 𝔤)

namespace IsHarishChandraModule

/-- **`Z`-finiteness of Harish-Chandra modules.** If `M` is an admissible
`(𝔤, K)`-module generated over `𝔤` by a finite set, and `K` commutes with the action of the centre
`Z(U(𝔤))`, then the annihilator of `M` in `Z(U(𝔤))` has finite codimension. The hypothesis `hZ`
holds when `Ad(K)` fixes `Z(U(𝔤))` (`TauCeti.GKModule.map_centralAction_of_map_eq`). -/
theorem finiteDimensional_quotient_ker_centralAction (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    FiniteDimensional k (Z ⧸ RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V)) := by
  obtain ⟨s, hs⟩ := hM.exists_lieSpan_eq_top
  obtain ⟨W, hW, hsW⟩ := exists_finiteDimensional_subrepresentation_of_finset s
    fun v _ ↦ M.isGFinite v
  have := hM.hasFiniteMultiplicities.finiteDimensional_of_finiteDimensional W.toRepresentation
  let T : Z →ₗ[k] IntertwiningMap W.toRepresentation M.ρ :=
    { toFun z := ⟨(centralAction k 𝔤 V z).comp W.toSubmodule.subtype, fun g ↦
        LinearMap.ext fun w ↦ (hZ g z w).symm⟩
      map_add' z z' := by ext w; simp
      map_smul' c z := by ext w; simp }
  have hT (z) (h : T z = 0) : centralAction k 𝔤 V z = 0 :=
    centralAction_eq_zero_of_lieSpan_eq_top hs fun v hv ↦ congr($h ⟨v, hsW v hv⟩)
  have hle : T.ker ≤ (centralAction k 𝔤 V).toLinearMap.ker := fun z hz ↦ hT z hz
  have : FiniteDimensional k (centralAction k 𝔤 V).toLinearMap.range := by
    have h₁ : FiniteDimensional k (_ ⧸ T.ker) := T.quotKerEquivRange.symm.finiteDimensional
    have h₂ : FiniteDimensional k (_ ⧸ (centralAction k 𝔤 V).toLinearMap.ker) :=
      Module.Finite.of_surjective _ (Submodule.factor_surjective hle)
    exact (centralAction k 𝔤 V).toLinearMap.quotKerEquivRange.finiteDimensional
  exact Module.Finite.of_injective
    ((Ideal.kerLiftAlg (centralAction k 𝔤 V)).toLinearMap.codRestrict
      (centralAction k 𝔤 V).toLinearMap.range fun z ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨z, rfl⟩)
    fun z z' h ↦ Ideal.kerLiftAlg_injective _ congr(($h).val)

variable [IsAlgClosed k]

/-- Over an algebraically closed field, a finite product of kernels of characters of the centre
kills a Harish-Chandra module on which `K` commutes with the centre. -/
theorem exists_multiset_prod_ker_centralAction_eq_zero (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    ∃ s : Multiset (Z →ₐ[k] k),
      ∀ z ∈ (s.map fun χ : Z →ₐ[k] k ↦ RingHom.ker (χ : Z →+* k)).prod,
        centralAction k 𝔤 V z = 0 := by
  have := hM.finiteDimensional_quotient_ker_centralAction hZ
  obtain ⟨s, hs⟩ := Ideal.exists_multiset_prod_ker_le_of_finiteDimensional (k := k)
    (RingHom.ker (centralAction k 𝔤 V : Z →+* Module.End k V))
  exact ⟨s, fun z hz ↦ hs hz⟩

/-- **The decomposition of a Harish-Chandra module by generalized infinitesimal characters.** Over
an algebraically closed field, a Harish-Chandra module on which `K` commutes with the centre is the
direct sum of its generalized eigenspaces for the centre. By
`TauCeti.GKModule.IsHarishChandraModule.finite_setOf_generalizedCharacter_ne_bot`, only finitely
many summands are nonzero. -/
theorem isInternal_generalizedCharacter [DecidableEq (Z →ₐ[k] k)]
    (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    DirectSum.IsInternal
      fun χ : Z →ₐ[k] k ↦
        (generalizedCharacter k 𝔤 V χ).toSubmodule :=
  let ⟨s, hs⟩ := hM.exists_multiset_prod_ker_centralAction_eq_zero hZ
  TauCeti.UniversalEnvelopingAlgebra.isInternal_generalizedCharacter
    (iSup_generalizedCharacter_eq_top_of_forall_mem_prod s hs)

/-- Over an algebraically closed field, only finitely many characters of the centre have a nonzero
generalized eigenspace in a Harish-Chandra module on which `K` commutes with the centre. -/
theorem finite_setOf_generalizedCharacter_ne_bot (hM : M.IsHarishChandraModule)
    (hZ : ∀ (g : K) (z : Z) (v : V),
      M.ρ g (centralAction k 𝔤 V z v) = centralAction k 𝔤 V z (M.ρ g v)) :
    {χ : Z →ₐ[k] k |
      generalizedCharacter k 𝔤 V χ ≠ ⊥}.Finite := by
  obtain ⟨s, hs⟩ := hM.exists_multiset_prod_ker_centralAction_eq_zero hZ
  obtain ⟨t, ht⟩ := hM.exists_lieSpan_eq_top
  refine iSupIndep_generalizedCharacter.finite_ne_bot_of_isCompactElement ?_
  rw [iSup_generalizedCharacter_eq_top_of_forall_mem_prod s hs, ← ht,
    ← Set.biUnion_of_singleton (t : Set V)]
  simp_rw [LieSubmodule.span_iUnion]
  exact IsCompactElement.biSup t.finite_toSet fun v _ ↦
    LieSubmodule.isCompactElement_lieSpan_singleton k 𝔤 v

end IsHarishChandraModule

end TauCeti.GKModule
