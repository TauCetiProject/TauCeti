/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair.Reduction
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Basic

/-!
# Rings of integral elements under tilting

Let `B` be a perfectoid Tate ring with tilt `B♭`. Sending a ring of integral elements `B⁺` of `B`
to its integral tilt `B♭⁺ = {x ∈ B♭ | x♯ ∈ B⁺}` is an inclusion-preserving bijection from the rings
of integral elements of `B` onto those of `B♭`; in particular the Huber pairs on `B` and on `B♭`
correspond under `TauCeti.Huber.Pair.tilt`, and `B°` goes to `B♭°`.

The comparison goes through the canonical reductions. The sharp map `x ↦ x♯` is additive modulo
`p`, and `x♯` is topologically nilpotent exactly when `x` is; so it induces an injective ring
homomorphism `B♭° ⧸ B♭°° → B° ⧸ B°°`. Since `B` is perfectoid, every element of `B°` is congruent
to some `x♯` modulo `p`, so this is a ring isomorphism
(`TauCeti.Perfectoid.uniformTilt.canonicalReductionEquiv`). Under it, `B⁺` and `B♭⁺` have the same
image, because `B⁺` contains `B°°`. As rings of integral elements are determined by their images in
the canonical reduction, which may be any integrally closed subring
(`TauCeti.Huber.ringOfIntegralElementsOrderIso`), the bijection follows. Its inverse sends a ring
of integral elements `C` of `B♭` to the set of `b ∈ B°` congruent to `x♯` for some `x ∈ C` modulo a
topologically nilpotent element.

## Main definitions

* `TauCeti.Perfectoid.uniformTilt.canonicalReductionEquiv`: the isomorphism
  `B♭° ⧸ B♭°° ≃+* B° ⧸ B°°` induced by the sharp map.
* `TauCeti.Perfectoid.uniformTilt.plusSubringOrderIso`: the order isomorphism `B⁺ ↦ B♭⁺` between
  the rings of integral elements of `B` and of `B♭`.

## Main results

* `TauCeti.Perfectoid.uniformTilt.plusSubring_powerBoundedSubring`: `B°` goes to `B♭°`.
* `TauCeti.Perfectoid.uniformTilt.plusSubring_le_plusSubring_iff`: `B♭⁺ ⊆ B♭⁺'` iff `B⁺ ⊆ B⁺'`.
* `TauCeti.Perfectoid.uniformTilt.map_canonicalReductionEquiv_ringOfIntegralElementsOrderIso`:
  `B⁺` and `B♭⁺` have the same image in the common canonical reduction.
* `TauCeti.Perfectoid.uniformTilt.mem_plusSubringOrderIso_symm_iff`: the inverse bijection.
* `TauCeti.Huber.Pair.tilt_bijective`, `TauCeti.Huber.Pair.tilt_plus_le_iff`: tilting is a
  bijection between the Huber pairs on `B` and on `B♭`, preserving inclusions of plus rings.

## References

* P. Scholze, *Étale cohomology of diamonds*, Lemma 3.11.
* P. Scholze and J. Weinstein, *Berkeley lectures on `p`-adic geometry*, Lemma 6.2.5.
* P. Scholze, *Perfectoid spaces*, Lemma 6.2 and its proof.
* K. S. Kedlaya, *Nonarchimedean geometry of Witt vectors and the tilting equivalence*, Arizona
  Winter School 2017, Lemma 2.7.10.
-/

public section

open TauCeti.Huber

namespace TauCeti.Perfectoid.uniformTilt

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

omit [Fact p.Prime] [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsUniform B] in
/-- `p` lies in the ideal `B°°` of topologically nilpotent elements of `B°`. -/
private theorem natCast_mem_topologicallyNilpotentIdeal :
    (p : powerBoundedSubring B) ∈ topologicallyNilpotentIdeal B :=
  mem_topologicallyNilpotentIdeal.mpr (by
    simpa only [SubringClass.coe_natCast] using (Fact.out : IsTopologicallyNilpotent (p : B)))

section Order

variable [IsPerfectoidTateRing p B]

/-- **Tilting preserves and reflects inclusions of rings of integral elements** of a perfectoid
Tate ring: `B♭⁺ ⊆ C♭⁺` exactly when `B⁺ ⊆ C⁺`. In particular a ring of integral elements is
determined by its integral tilt. -/
theorem plusSubring_le_plusSubring_iff {Bplus Cplus : Subring B}
    (hB : IsRingOfIntegralElements Bplus) (hC : IsRingOfIntegralElements Cplus) :
    plusSubring p hB ≤ plusSubring p hC ↔ Bplus ≤ Cplus := by
  refine ⟨fun hle b hb ↦ ?_, plusSubring_mono hB hC⟩
  -- `b = x♯ + d` with `x ∈ B♭°` and `d` topologically nilpotent, so `d ∈ B⁺ ∩ C⁺`
  obtain ⟨x, hx⟩ := sharpQuot_surjective (p := p) (topologicallyNilpotentIdeal B)
    natCast_mem_topologicallyNilpotentIdeal
    (Ideal.Quotient.mk _ ⟨b, hB.le_powerBoundedSubring hb⟩)
  rw [sharpQuot_apply, Ideal.Quotient.eq, mem_topologicallyNilpotentIdeal, AddSubgroupClass.coe_sub,
    coe_plusSharp] at hx
  have hd : IsTopologicallyNilpotent (b - coeff p B 0 x) := by simpa using hx.neg
  have hxB : coeff p B 0 x ∈ Bplus := by
    simpa using sub_mem hb (hB.mem_of_isTopologicallyNilpotent hd)
  have hxC := mem_plusSubring_iff_coeff_zero.mp (hle (mem_plusSubring_iff_coeff_zero.mpr hxB))
  simpa using add_mem hxC (hC.mem_of_isTopologicallyNilpotent hd)

end Order

section Reduction

variable [IsTateRing (uniformTilt p B)]

/-- **The integral tilt of `B°` is `B♭°`**: an element of the tilt is power-bounded exactly when
its sharp is. -/
theorem plusSubring_powerBoundedSubring :
    plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) =
      powerBoundedSubring (uniformTilt p B) :=
  le_antisymm (plusSubring_le_powerBoundedSubring _) powerBoundedSubring_le_plusSubring

/-- The sharp of a power-bounded element of the tilt is power-bounded. -/
theorem coeff_zero_mem_powerBoundedSubring {x : uniformTilt p B}
    (hx : x ∈ powerBoundedSubring (uniformTilt p B)) : coeff p B 0 x ∈ powerBoundedSubring B :=
  mem_plusSubring_iff_coeff_zero.mp (powerBoundedSubring_le_plusSubring hx)

/-- The reduction `B♭° → B° ⧸ B°°` of the sharp map. -/
private noncomputable def sharpReduction :
    powerBoundedSubring (uniformTilt p B) →+* CanonicalReduction B :=
  (sharpQuot (isRingOfIntegralElements_powerBoundedSubring B) (topologicallyNilpotentIdeal B)
    natCast_mem_topologicallyNilpotentIdeal).comp
    (RingEquiv.subringCongr plusSubring_powerBoundedSubring.symm).toRingHom

private theorem sharpReduction_apply (x : powerBoundedSubring (uniformTilt p B)) :
    sharpReduction x =
      Ideal.Quotient.mk _ ⟨coeff p B 0 x, coeff_zero_mem_powerBoundedSubring x.property⟩ := by
  rw [sharpReduction, RingHom.comp_apply, sharpQuot_apply]
  exact congrArg _ (Subtype.ext (coe_plusSharp _ _))

/-- The kernel of `B♭° → B° ⧸ B°°` is `B♭°°`, as topological nilpotence in the tilt is detected by
the sharp. -/
private theorem ker_sharpReduction :
    RingHom.ker (sharpReduction (p := p) (B := B)) =
      topologicallyNilpotentIdeal (uniformTilt p B) := by
  ext x
  rw [RingHom.mem_ker, sharpReduction_apply, Ideal.Quotient.eq_zero_iff_mem,
    mem_topologicallyNilpotentIdeal, mem_topologicallyNilpotentIdeal,
    isTopologicallyNilpotent_iff_coeff_zero]

variable [IsPerfectoidTateRing p B]

private theorem sharpReduction_surjective :
    Function.Surjective (sharpReduction (p := p) (B := B)) :=
  (sharpQuot_surjective _ natCast_mem_topologicallyNilpotentIdeal).comp (RingEquiv.surjective _)

variable (p) in
/-- **The canonical reductions of a perfectoid Tate ring and of its tilt agree**: the sharp map
induces a ring isomorphism `B♭° ⧸ B♭°° ≃+* B° ⧸ B°°`, sending the class of `x` to the class of
`x♯`. -/
noncomputable def canonicalReductionEquiv :
    CanonicalReduction (uniformTilt p B) ≃+* CanonicalReduction B :=
  (Ideal.quotEquivOfEq ker_sharpReduction.symm).trans
    (RingHom.quotientKerEquivOfSurjective sharpReduction_surjective)

@[simp]
theorem canonicalReductionEquiv_mk (x : powerBoundedSubring (uniformTilt p B)) :
    canonicalReductionEquiv p (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ ⟨coeff p B 0 x, coeff_zero_mem_powerBoundedSubring x.property⟩ := by
  rw [canonicalReductionEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, sharpReduction_apply]

/-- The class of `x ∈ B♭°` corresponds to the class of `b ∈ B°` exactly when `b - x♯` is
topologically nilpotent. -/
private theorem canonicalReductionEquiv_mk_eq_mk_iff (x : powerBoundedSubring (uniformTilt p B))
    (b : powerBoundedSubring B) :
    canonicalReductionEquiv p (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ b ↔
      IsTopologicallyNilpotent ((b : B) - coeff p B 0 x) := by
  rw [canonicalReductionEquiv_mk, eq_comm, Ideal.Quotient.eq, mem_topologicallyNilpotentIdeal,
    AddSubgroupClass.coe_sub]

variable (p) in
/-- **A ring of integral elements and its integral tilt have the same image in the canonical
reduction**: under `B♭° ⧸ B♭°° ≃+* B° ⧸ B°°`, the image of `B♭⁺` is the image of `B⁺`. -/
theorem map_canonicalReductionEquiv_ringOfIntegralElementsOrderIso {Bplus : Subring B}
    (h : IsRingOfIntegralElements Bplus) :
    (ringOfIntegralElementsOrderIso (uniformTilt p B)
        ⟨plusSubring p h, isRingOfIntegralElements_plusSubring h⟩).val.map
        (canonicalReductionEquiv p (B := B) : CanonicalReduction (uniformTilt p B) →+* _) =
      (ringOfIntegralElementsOrderIso B ⟨Bplus, h⟩).val := by
  ext y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((canonicalReductionEquiv p).symm
    (Ideal.Quotient.mk (topologicallyNilpotentIdeal B) b))
  have hd : IsTopologicallyNilpotent ((b : B) - coeff p B 0 x) :=
    (canonicalReductionEquiv_mk_eq_mk_iff x b).mp (by rw [hx, RingEquiv.apply_symm_apply])
  have hd' := h.mem_of_isTopologicallyNilpotent hd
  rw [Subring.mem_map_equiv, ← hx, mk_mem_ringOfIntegralElementsOrderIso_iff,
    mk_mem_ringOfIntegralElementsOrderIso_iff, mem_plusSubring_iff_coeff_zero]
  exact ⟨fun hx ↦ by simpa using add_mem hx hd', fun hb ↦ by simpa using sub_mem hb hd'⟩

/-- The ring of integral elements of `B` whose image in the canonical reduction corresponds to that
of a ring of integral elements `C` of the tilt. -/
private noncomputable def plusSubringInv
    (C : {C : Subring (uniformTilt p B) // IsRingOfIntegralElements C}) :
    {Bplus : Subring B // IsRingOfIntegralElements Bplus} :=
  (ringOfIntegralElementsOrderIso B).symm
    ⟨(ringOfIntegralElementsOrderIso _ C).val.map
      (canonicalReductionEquiv p (B := B) : CanonicalReduction (uniformTilt p B) →+* _), by
      have := (ringOfIntegralElementsOrderIso _ C).property
      rw [Subring.map_equiv_eq_comap_symm]
      infer_instance⟩

/-- The integral tilt of `plusSubringInv C` is `C`: both have the same image in the canonical
reduction of the tilt. -/
private theorem plusSubring_plusSubringInv
    (C : {C : Subring (uniformTilt p B) // IsRingOfIntegralElements C}) :
    plusSubring p (plusSubringInv (p := p) C).property = C.val := by
  have h := map_canonicalReductionEquiv_ringOfIntegralElementsOrderIso p
    (plusSubringInv (p := p) C).property
  rw [Subtype.coe_eta, plusSubringInv, OrderIso.apply_symm_apply] at h
  have h' := congrArg (Subring.comap (canonicalReductionEquiv p (B := B) :
    CanonicalReduction (uniformTilt p B) →+* CanonicalReduction B)) h
  rw [Subring.comap_map_eq_self_of_injective (canonicalReductionEquiv p).injective,
    Subring.comap_map_eq_self_of_injective (canonicalReductionEquiv p).injective] at h'
  exact congrArg Subtype.val ((ringOfIntegralElementsOrderIso _).injective (Subtype.ext h'))

variable (p) in
/-- **Rings of integral elements correspond under tilting.** For a perfectoid Tate ring `B`,
`B⁺ ↦ B♭⁺ = {x ∈ B♭ | x♯ ∈ B⁺}` is an inclusion-preserving bijection from the rings of integral
elements of `B` onto those of its tilt. The inverse sends `C` to the set of `b ∈ B°` congruent to
`x♯` for some `x ∈ C` modulo a topologically nilpotent element
(`TauCeti.Perfectoid.uniformTilt.mem_plusSubringOrderIso_symm_iff`). -/
noncomputable def plusSubringOrderIso :
    {Bplus : Subring B // IsRingOfIntegralElements Bplus} ≃o
      {C : Subring (uniformTilt p B) // IsRingOfIntegralElements C} where
  toFun Bplus := ⟨plusSubring p Bplus.property, isRingOfIntegralElements_plusSubring Bplus.property⟩
  invFun := plusSubringInv
  left_inv Bplus := by
    rw [plusSubringInv, OrderIso.symm_apply_eq]
    exact Subtype.ext (map_canonicalReductionEquiv_ringOfIntegralElementsOrderIso p Bplus.property)
  right_inv C := Subtype.ext (plusSubring_plusSubringInv C)
  map_rel_iff' {Bplus Cplus} := plusSubring_le_plusSubring_iff Bplus.property Cplus.property

@[simp]
theorem coe_plusSubringOrderIso_apply
    (Bplus : {Bplus : Subring B // IsRingOfIntegralElements Bplus}) :
    (plusSubringOrderIso p Bplus).val = plusSubring p Bplus.property :=
  (rfl)

private theorem plusSubringOrderIso_symm_apply
    (C : {C : Subring (uniformTilt p B) // IsRingOfIntegralElements C}) :
    (plusSubringOrderIso p).symm C = plusSubringInv C :=
  (rfl)

/-- **The ring of integral elements of `B` with a given integral tilt `C`** consists of the
`b ∈ B°` congruent to `x♯` for some `x ∈ C` modulo a topologically nilpotent element. -/
theorem mem_plusSubringOrderIso_symm_iff
    (C : {C : Subring (uniformTilt p B) // IsRingOfIntegralElements C}) {b : B} :
    b ∈ ((plusSubringOrderIso p).symm C).val ↔ b ∈ powerBoundedSubring B ∧
      ∃ x ∈ C.val, IsTopologicallyNilpotent (b - coeff p B 0 x) := by
  rw [plusSubringOrderIso_symm_apply, plusSubringInv, mem_ringOfIntegralElementsOrderIso_symm_iff]
  refine ⟨fun ⟨hb, hm⟩ ↦ ⟨hb, ?_⟩, fun ⟨hb, x, hxC, hd⟩ ↦ ⟨hb, ?_⟩⟩
  · rw [Subring.mem_map_equiv] at hm
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective
      ((canonicalReductionEquiv p).symm (Ideal.Quotient.mk (topologicallyNilpotentIdeal B) ⟨b, hb⟩))
    rw [← hx, mk_mem_ringOfIntegralElementsOrderIso_iff] at hm
    exact ⟨x, hm, (canonicalReductionEquiv_mk_eq_mk_iff x ⟨b, hb⟩).mp
      (by rw [hx, RingEquiv.apply_symm_apply])⟩
  · let z : powerBoundedSubring (uniformTilt p B) := ⟨x, C.property.le_powerBoundedSubring hxC⟩
    have hz := (canonicalReductionEquiv_mk_eq_mk_iff z ⟨b, hb⟩).mpr hd
    rw [Subring.mem_map_equiv, ← hz, RingEquiv.symm_apply_apply,
      mk_mem_ringOfIntegralElementsOrderIso_iff]
    exact hxC

end Reduction

end TauCeti.Perfectoid.uniformTilt

namespace TauCeti.Huber.Pair

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [IsPerfectoidTateRing p B]

/-- **Tilting preserves and reflects inclusions of plus rings** of Huber pairs on a perfectoid
Tate ring. -/
theorem tilt_plus_le_iff {P Q : Pair B} :
    (P.tilt (p := p)).plus ≤ (Q.tilt (p := p)).plus ↔ P.plus ≤ Q.plus := by
  rw [tilt_plus, tilt_plus]
  exact uniformTilt.plusSubring_le_plusSubring_iff _ _

/-- **Huber pairs correspond under tilting**: for a perfectoid Tate ring `B`, every Huber pair on
the tilt `B♭` is the tilt of exactly one Huber pair on `B`. -/
theorem tilt_bijective : Function.Bijective (tilt (p := p) : Pair B → Pair (uniformTilt p B)) := by
  refine ⟨fun P Q h ↦ ?_, fun C ↦ ?_⟩
  · have h := congrArg Pair.plus h
    exact Pair.ext (le_antisymm (tilt_plus_le_iff.mp h.le) (tilt_plus_le_iff.mp h.ge))
  · set Bplus := (uniformTilt.plusSubringOrderIso p).symm ⟨C.plus, C.isRingOfIntegralElements⟩
    refine ⟨⟨Bplus.val, Bplus.property⟩, Pair.ext ?_⟩
    rw [tilt_plus, ← uniformTilt.coe_plusSubringOrderIso_apply, OrderIso.apply_symm_apply]

end TauCeti.Huber.Pair
