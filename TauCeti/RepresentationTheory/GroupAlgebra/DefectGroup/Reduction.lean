/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nakayama
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift
public import TauCeti.RepresentationTheory.GroupAlgebra.DefectGroup.Basic
public import TauCeti.RepresentationTheory.GroupAlgebra.OrbitSum

/-!
# Defect groups and reduction of coefficients

Let `π : R → S` be a surjective homomorphism of commutative rings whose kernel lies in the Jacobson
radical `Ring.jacobson R`, for instance the reduction `O → k` of a complete discrete valuation
ring onto its residue field. For a finite group `G`, an idempotent `b` of the centre `R[G]^G`
and a subgroup `P`, `b ∈ Tr_P^G(R[G]^P)` exactly when its reduction `π(b)` lies in `Tr_P^G(S[G]^P)`
(`TauCeti.mem_relTraceIdeal_iff_conjInvariantsMap_mem`).

The forward implication is that reduction commutes with relative traces. Conversely, if
`π(b) = Tr_P^G(a')`, lift `a'` to `a ∈ R[G]^P`; then `t = b Tr_P^G(a)` lies in the ideal
`T = Tr_P^G(R[G]^P)` and reduces to `π(b)`, so `b − t` has all coordinates in `ker π` in the
basis of class sums. Hence `Z b = T b + (ker π) Z b` for `Z = R[G]^G`, and Nakayama's lemma for
the finitely generated `R`-module `Z b` gives `Z b = T b`, so `b ∈ T`.

So the defect groups of the reduction of a block idempotent `b`, read through the minimal trace
subgroups of `π(b)` (`TauCeti.isDefectGroup_iff_minimal`), are exactly the subgroups `D` minimal
with `b ∈ Tr_D^G(R[G]^D)` (`TauCeti.isDefectGroup_conjInvariantsMap_iff_minimal`; Webb, §12.3,
p. 235, and Theorem 12.4.5, p. 241).

When `R` is Henselian along `ker π`, reduction is a bijection from the blocks of `R[G]` onto those
of `S[G]` (`TauCeti.bijOn_centerMapRingHom_isBlockIdempotent`). Reading the defect groups of a
block of `R[G]` through its reduction, it restricts to a bijection between the blocks with
defect group `D` (`TauCeti.blockReductionEquiv`).

## Main definitions

* `TauCeti.blockReductionEquiv`: reduction, a bijection from the blocks of `R[G]` with defect group
  `D` onto those of `S[G]`.

## Main results

* `TauCeti.mem_relTraceIdeal_iff_conjInvariantsMap_mem`: a central idempotent is a trace from `P`
  exactly when its reduction is.
* `TauCeti.isDefectGroup_conjInvariantsMap_iff_minimal`: the defect groups of the reduction of a
  central idempotent with primitive reduction are the minimal subgroups `D` with
  `b ∈ Tr_D^G(R[G]^D)`.
* `TauCeti.bijOn_centerMapRingHom_isBlockIdempotent_isDefectGroup`: reduction is a bijection
  between the blocks with defect group `D`, for `R` Henselian along `ker π`.
* `TauCeti.IsBlockIdempotent.isDefectGroup_centerMapRingHom_iff_minimal`: for `R` Henselian along
  `ker π`, the defect groups of the reduction of a block `b` are the subgroups `D` minimal with
  `b = Tr_D^G(a)` for some `a ∈ R[G]^D`.
* `TauCeti.IsBlockIdempotent.exists_finrank_eq_index_mul_trace`: for such a defect group `D`, the
  rank of a representation in the block is `|G : D|` times the trace of an element of `R[G]`.
* `TauCeti.IsBlockIdempotent.isDefectGroup_centerMapRingHom_bot_iff`: for `R` Henselian along
  `ker π`, the reduction of a block `b` has defect group `1` exactly when `b = Tr_1^G(a)` for some
  `a ∈ R[G]`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, §12.3, p. 235, and Theorem 12.4.5,
  p. 241.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {R S G : Type*} [CommRing R] [CommRing S] [Group G] [Finite G] {π : R →+* S}

/-- **A central idempotent is a trace from `P` exactly when its reduction is.** Let
`π : R → S` be a surjective homomorphism of commutative rings whose kernel lies in the Jacobson
radical of `R`, and `b` an idempotent of `R[G]^G`, `G` finite. Then `b ∈ Tr_P^G(R[G]^P)` exactly
when its reduction lies in `Tr_P^G(S[G]^P)`. -/
theorem mem_relTraceIdeal_iff_conjInvariantsMap_mem (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≤ Ring.jacobson R) {b : conjInvariants R (⊤ : Subgroup G)}
    (hb : IsIdempotentElem b) {P : Subgroup G} :
    b ∈ relTraceIdeal R (le_top : P ≤ ⊤) ↔
      conjInvariantsMap π ⊤ b ∈ relTraceIdeal S (le_top : P ≤ ⊤) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := (mem_relTraceIdeal_iff le_top).1 h
    exact (mem_relTraceIdeal_iff le_top).2
      ⟨conjInvariantsMap π P a, by rw [← ha, conjInvariantsMap_relTrace]⟩
  obtain ⟨a', ha'⟩ := (mem_relTraceIdeal_iff le_top).1 h
  obtain ⟨a, rfl⟩ := conjInvariantsMap_surjective π hπ P a'
  set T := relTraceIdeal R (le_top : P ≤ ⊤)
  set t := b * relTrace R P ⊤ a
  have htT : t ∈ T := T.mul_mem_left b (relTrace_mem_relTraceIdeal _ a)
  have htb : t * b = t := by rw [mul_comm, ← mul_assoc, hb.eq]
  have hbt : b - t ∈ RingHom.ker π • (⊤ : Submodule R (conjInvariants R (⊤ : Subgroup G))) := by
    refine mem_smul_top_of_conjInvariantsMap_eq_zero π ?_
    rw [map_sub, map_mul, conjInvariantsMap_relTrace, ha',
      (hb.map (conjInvariantsMap π ⊤)).eq, sub_self]
  -- Nakayama's lemma for `M = Z b` and `N = T b` with `Z = R[G]^G`.
  let f := LinearMap.mulRight R b
  let M := Submodule.map f ⊤
  let N := Submodule.map f (T.restrictScalars R)
  have hM : M.FG := Submodule.FG.map f
    (Module.Finite.fg_top (R := R) (M := conjInvariants R (⊤ : Subgroup G)))
  have hMN : M ≤ N ⊔ RingHom.ker π • M := by
    rintro _ ⟨z, -, rfl⟩
    have hsplit : f z = f (z * t) + f (z * (b - t)) := by
      simp only [f, LinearMap.mulRight_apply, mul_sub, sub_mul, mul_assoc, htb, hb.eq]
      abel
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨z * t, T.mul_mem_left z htT, rfl⟩ ?_
    have hz : z * (b - t) ∈ RingHom.ker π • (⊤ : Submodule R (conjInvariants R ⊤)) := by
      have := Submodule.mem_map_of_mem (f := LinearMap.mulLeft R z) hbt
      rw [Submodule.map_smul''] at this
      exact Submodule.smul_mono le_rfl le_top this
    have := Submodule.mem_map_of_mem (f := f) hz
    rwa [Submodule.map_smul''] at this
  obtain ⟨y, hy, hyb⟩ := Submodule.mem_map.1 (Submodule.le_of_le_smul_of_le_jacobson hM hker hMN
    (show b ∈ M from ⟨b, Submodule.mem_top, hb.eq⟩))
  rw [← hyb]
  exact T.mul_mem_right b ((Submodule.restrictScalars_mem R T y).1 hy)

/-- **Defect groups through a lift.** Let `π : R → S` be a surjective homomorphism of commutative
rings whose kernel lies in the Jacobson radical of `R`, with `S` Artinian of characteristic `p`,
and `b` an idempotent of `R[G]^G` whose reduction `π(b)` is primitive in `S[G]^G`, for instance a
block idempotent of `O[G]` for a complete discrete valuation ring `O` with residue field `k`. Then
the defect groups of `π(b)` are exactly the subgroups `D` minimal with `b ∈ Tr_D^G(R[G]^D)`. -/
theorem isDefectGroup_conjInvariantsMap_iff_minimal [IsArtinianRing S] {p : ℕ} [Fact p.Prime]
    [CharP S p] (hπ : Function.Surjective π) (hker : RingHom.ker π ≤ Ring.jacobson R)
    {b : conjInvariants R (⊤ : Subgroup G)} (hb : IsIdempotentElem b)
    (he : IsPrimitiveIdempotent (conjInvariantsMap π ⊤ b)) {D : Subgroup G} :
    IsDefectGroup S p (conjInvariantsMap π ⊤ b : MonoidAlgebra S G) D ↔
      Minimal (fun Q : Subgroup G => b ∈ relTraceIdeal R (le_top : Q ≤ ⊤)) D := by
  rw [isDefectGroup_iff_minimal he]
  simp only [mem_relTraceIdeal_iff_conjInvariantsMap_mem hπ hker hb]

section BlockReduction

variable (I : Ideal R) [HenselianRing R I] (p : ℕ) (D : Subgroup G)

/-- **Reduction is a bijection between the blocks with defect group `D`.** If `R` is Henselian
along the kernel `I` of a surjection `π : R → S`, reduction maps the blocks of `R[G]` whose
reductions have defect group `D` bijectively onto the blocks of `S[G]` with defect group `D`. -/
theorem bijOn_centerMapRingHom_isBlockIdempotent_isDefectGroup (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I) :
    Set.BijOn (centerMapRingHom G π)
      {b | IsBlockIdempotent b ∧
        IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) D}
      {c | IsBlockIdempotent c ∧ IsDefectGroup S p (c : MonoidAlgebra S G) D} :=
  (bijOn_centerMapRingHom_isBlockIdempotent (G := G) I hπ hker).inter_mapsTo
    (Set.mapsTo_preimage _
      {c : Subalgebra.center S (MonoidAlgebra S G) | IsDefectGroup S p (c : MonoidAlgebra S G) D})
    Set.inter_subset_right

/-- Reduction, as a bijection from the blocks of `R[G]` with defect group `D` (the defect groups of
their reductions) onto the blocks of `S[G]` with defect group `D`. -/
noncomputable def blockReductionEquiv (hπ : Function.Surjective π) (hker : RingHom.ker π = I) :
    {b : Subalgebra.center R (MonoidAlgebra R G) // IsBlockIdempotent b ∧
        IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) D} ≃
      {c : Subalgebra.center S (MonoidAlgebra S G) // IsBlockIdempotent c ∧
        IsDefectGroup S p (c : MonoidAlgebra S G) D} :=
  (bijOn_centerMapRingHom_isBlockIdempotent_isDefectGroup I p D hπ hker).equiv _

@[simp]
theorem coe_blockReductionEquiv_apply (hπ : Function.Surjective π) (hker : RingHom.ker π = I)
    (b : {b : Subalgebra.center R (MonoidAlgebra R G) // IsBlockIdempotent b ∧
        IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) D}) :
    (blockReductionEquiv I p D hπ hker b : Subalgebra.center S (MonoidAlgebra S G)) =
      centerMapRingHom G π b :=
  (rfl)

/-- The inverse of `blockReductionEquiv` lifts: its value reduces to the given block. -/
@[simp]
theorem centerMapRingHom_blockReductionEquiv_symm_apply (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I)
    (c : {c : Subalgebra.center S (MonoidAlgebra S G) // IsBlockIdempotent c ∧
        IsDefectGroup S p (c : MonoidAlgebra S G) D}) :
    centerMapRingHom G π ((blockReductionEquiv I p D hπ hker).symm c).val = c := by
  rw [← coe_blockReductionEquiv_apply I p D hπ hker, Equiv.apply_symm_apply]

variable {p D} in
/-- **Defect groups of a block through its lift.** If `R` is Henselian along the kernel `I` of a
surjection `π : R → S` onto an Artinian ring of characteristic `p`, the defect groups of the
reduction of a block idempotent `b` of `R[G]` are exactly the subgroups `D` minimal with
`b = Tr_D^G(a)` for some `a ∈ R[G]^D`. -/
theorem IsBlockIdempotent.isDefectGroup_centerMapRingHom_iff_minimal [IsArtinianRing S]
    [Fact p.Prime] [CharP S p] (hπ : Function.Surjective π) (hker : RingHom.ker π = I)
    {b : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b) :
    IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) D ↔
      Minimal (fun Q : Subgroup G ↦ ∃ a : conjInvariants R Q,
        (relTrace R Q ⊤ a : MonoidAlgebra R G) = b) D := by
  have hblock := (isBlockIdempotent_centerMapRingHom_iff I hπ hker hb.isIdempotentElem).2 hb
  let z : conjInvariants R (⊤ : Subgroup G) := ⟨b, center_le_conjInvariants ⊤ b.property⟩
  have hzb : conjInvariantsMap π ⊤ z =
      ⟨centerMapRingHom G π b, center_le_conjInvariants ⊤ (Subtype.property _)⟩ :=
    Subtype.ext (by rw [coe_conjInvariantsMap, coe_centerMapRingHom])
  have h := isDefectGroup_conjInvariantsMap_iff_minimal hπ (hker.le.trans HenselianRing.jac)
    hb.isPrimitiveIdempotent_conjInvariants.isIdempotentElem
    (hzb ▸ hblock.isPrimitiveIdempotent_conjInvariants) (D := D)
  simpa only [z, coe_conjInvariantsMap, coe_centerMapRingHom, mem_relTraceIdeal_iff,
    Subtype.ext_iff] using h

variable {p D} in
/-- **The rank of a representation in a block** is the index of a defect group times a trace. Let
`R` be Henselian along the kernel `I` of a surjection `π : R → S` onto an Artinian ring of
characteristic `p`, and `D` a defect group of the reduction of a block idempotent `b` of `R[G]`. If
`b` acts as the identity on a representation `ρ` of `G` over an `R`-algebra `A`, on a free module,
then the rank of `ρ` is `|G : D|` times the trace on `ρ` of an element of `R[G]`. For a module of
infinite rank both sides are `0`, by the conventions of `Module.finrank` and `LinearMap.trace`. -/
theorem IsBlockIdempotent.exists_finrank_eq_index_mul_trace [IsArtinianRing S] [Fact p.Prime]
    [CharP S p] (hπ : Function.Surjective π) (hker : RingHom.ker π = I)
    {b : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b)
    (hD : IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) D) {A V : Type*}
    [CommRing A] [Algebra R A] [AddCommGroup V] [Module A V] [Module.Free A V]
    {ρ : Representation A G V} (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R A) b) = 1) :
    ∃ a : MonoidAlgebra R G, (Module.finrank A V : A) =
      D.index * LinearMap.trace A V (ρ.asAlgebraHom (mapRingHom G (algebraMap R A) a)) := by
  obtain ⟨a, ha⟩ := ((hb.isDefectGroup_centerMapRingHom_iff_minimal I hπ hker).1 hD).prop
  refine ⟨a, ?_⟩
  have h := ρ.trace_asAlgebraHom_relTrace (P := ⊤) (conjInvariantsMap (algebraMap R A) D a)
  rwa [← conjInvariantsMap_relTrace, coe_conjInvariantsMap, coe_conjInvariantsMap, ha, hρ,
    Module.End.one_eq_id, LinearMap.trace_id_eq_finrank, ← Subgroup.relIndex,
    Subgroup.relIndex_top_right, nsmul_eq_mul] at h

variable {p} in
/-- **Blocks whose reduction has defect group `1`.** If `R` is Henselian along the kernel `I` of a
surjection `π : R → S` onto an Artinian ring of characteristic `p`, the reduction of a block
idempotent `b` of `R[G]` has defect group `1` exactly when `b = Tr_1^G(a) = ∑_g g a g⁻¹` for some
`a ∈ R[G]`. -/
theorem IsBlockIdempotent.isDefectGroup_centerMapRingHom_bot_iff [Fintype G] [IsArtinianRing S]
    [Fact p.Prime] [CharP S p] (hπ : Function.Surjective π) (hker : RingHom.ker π = I)
    {b : Subalgebra.center R (MonoidAlgebra R G)} (hb : IsBlockIdempotent b) :
    IsDefectGroup S p (centerMapRingHom G π b : MonoidAlgebra S G) ⊥ ↔
      ∃ a : MonoidAlgebra R G, ∑ g : G, conjRepresentation R G g a = b := by
  rw [hb.isDefectGroup_centerMapRingHom_iff_minimal I hπ hker]
  refine Iff.trans ⟨fun h ↦ h.prop, fun h ↦ ⟨h, fun _ _ _ ↦ bot_le⟩⟩ ?_
  simp only [(conjInvariantsBotEquiv R).surjective.exists, coe_relTrace_bot_top,
    coe_conjInvariantsBotEquiv]

end BlockReduction

end TauCeti
