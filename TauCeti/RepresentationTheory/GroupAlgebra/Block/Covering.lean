/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Conjugation
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Basic
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson

/-!
# Covering and stabilizers of blocks

For a normal subgroup N of G, a block of G covers a block of N when the product of
their idempotents in the ambient group algebra is nonzero. The stabilizer of the block
of N consists of the group elements commuting with its idempotent. These are the two
conditions that select the blocks on either side of the Fong–Reynolds correspondence.

Both conditions can be checked after extending coefficients or reducing modulo an ideal
in the Jacobson radical. In particular they agree for blocks over a local ring and their
images over its residue field.

## References

* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Definition 1.16 and
  Theorem 1.19.
-/

public section

namespace TauCeti

open _root_.MonoidAlgebra
open scoped _root_.MonoidAlgebra

section Covering

variable {R S G H : Type*} [CommSemiring R] [CommSemiring S] [Monoid G] [Monoid H]
  {f : H →* G} {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[H]}

/-- The covering relation along a homomorphism. For an inclusion of a normal subgroup
and block idempotents this says that the ambient block covers the subgroup block. -/
def BlockCovers (f : H →* G) (B : Subalgebra.center R R[G]) (b : Subalgebra.center R R[H]) :
    Prop :=
  (B : R[G]) * mapDomain f (b : R[H]) ≠ 0

/-- The product criterion for covering. -/
theorem blockCovers_iff : BlockCovers f B b ↔ (B : R[G]) * mapDomain f (b : R[H]) ≠ 0 :=
  Iff.rfl

@[simp]
theorem not_blockCovers_zero_left : ¬ BlockCovers f 0 b := by simp [blockCovers_iff]

@[simp]
theorem not_blockCovers_zero_right : ¬ BlockCovers f B 0 := by simp [blockCovers_iff]

/-- A coefficient map with trivial kernel preserves and reflects covering. -/
theorem blockCovers_centerMapRingHom_iff {φ : R →+* S} (hφ : RingHom.ker φ = ⊥) :
    BlockCovers f (centerMapRingHom G φ B) (centerMapRingHom H φ b) ↔ BlockCovers f B b := by
  simp only [blockCovers_iff, coe_centerMapRingHom, ← mapRingHom_mapDomain, ← map_mul]
  apply not_congr
  rw [← RingHom.mem_ker, ker_mapRingHom, hφ, Ideal.map_bot, Ideal.mem_bot]

end Covering

/-- Covering of central idempotents can be read modulo any ideal in the Jacobson radical.
This includes reduction of lifted blocks to the residue field of a local ring. -/
theorem blockCovers_centerMapRingHom_iff_of_ker_le_jacobson
    {R S G H : Type*} [CommRing R] [CommSemiring S] [Monoid G] [Monoid H]
    {φ : R →+* S} (hφ : RingHom.ker φ ≤ Ring.jacobson R)
    {f : H →* G} {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[H]}
    (hB : IsIdempotentElem B) (hb : IsIdempotentElem b) :
    BlockCovers f (centerMapRingHom G φ B) (centerMapRingHom H φ b) ↔ BlockCovers f B b := by
  simp only [blockCovers_iff, coe_centerMapRingHom, ← mapRingHom_mapDomain, ← map_mul]
  have he : IsIdempotentElem ((B : R[G]) * mapDomain f (b : R[H])) := by
    rw [← mapDomainRingHom_apply]
    exact IsIdempotentElem.mul_of_commute (Subalgebra.mem_center_iff.mp B.property _).symm
      (hB.map (Subalgebra.center R R[G]).val)
      ((hb.map (Subalgebra.center R R[H]).val).map _)
  exact (he.mapRingHom_eq_zero_iff_of_ker_le_jacobson hφ).not

section Stabilizer

variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Group G]
  {N : Subgroup G} [N.Normal] {b : Subalgebra.center R R[N]} {g : G}

/-- The stabilizer in the ambient group of a central element of the normal subgroup
algebra under conjugation. -/
noncomputable def blockStabilizer (b : Subalgebra.center R R[N]) : Subgroup G :=
  (MulAction.stabilizer (R[N] ≃ₐ[R] R[N]) (b : R[N])).comap (conjNormalAlgAut R R N)

/-- The block stabilizer is the preimage of the stabilizer under algebra automorphisms. -/
theorem blockStabilizer_def :
    blockStabilizer b =
      (MulAction.stabilizer (R[N] ≃ₐ[R] R[N]) (b : R[N])).comap (conjNormalAlgAut R R N) :=
  (rfl)

/-- Membership in the stabilizer means that conjugation fixes the central element. -/
@[simp]
theorem mem_blockStabilizer_iff :
    g ∈ blockStabilizer b ↔ conjNormalAlgAut R R N g (b : R[N]) = b := by
  rw [blockStabilizer_def, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]

@[simp]
theorem blockStabilizer_zero :
    blockStabilizer (0 : Subalgebra.center R R[N]) = ⊤ := by
  ext
  simp

@[simp]
theorem blockStabilizer_one :
    blockStabilizer (1 : Subalgebra.center R R[N]) = ⊤ := by
  ext
  simp

/-- Conjugating a subgroup block conjugates its stabilizer in the ambient group. -/
theorem blockStabilizer_centerCongr_conjNormalAlgAut (g : G) (b : Subalgebra.center R R[N]) :
    blockStabilizer (Subalgebra.centerCongr (conjNormalAlgAut R R N g) b) =
      (blockStabilizer b).map (MulAut.conj g).toMonoidHom := by
  let := MulAction.compHom R[N] (conjNormalAlgAut R R N)
  rw [blockStabilizer_def, Subalgebra.centerCongr_apply_coe (conjNormalAlgAut R R N g) b,
    blockStabilizer_def]
  have hs (x : R[N]) : MulAction.stabilizer G x =
      (MulAction.stabilizer (R[N] ≃ₐ[R] R[N]) x).comap (conjNormalAlgAut R R N) := by
    ext
    simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.compHom_smul_def]
  simpa only [hs, MulAction.compHom_smul_def, AlgEquiv.smul_def] using
    MulAction.stabilizer_smul_eq_stabilizer_map_conj g (b : R[N])

/-- Covering is constant on conjugacy orbits of subgroup blocks. -/
@[simp]
theorem blockCovers_centerCongr_conjNormalAlgAut_iff {B : Subalgebra.center R R[G]} :
    BlockCovers N.subtype B (Subalgebra.centerCongr (conjNormalAlgAut R R N g) b) ↔
      BlockCovers N.subtype B b := by
  have hu := (Group.isUnit g).map (of R G)
  have hc : (Subalgebra.centerCongr (conjNormalAlgAut R R N g) b : R[N]) =
      conjNormalAlgAut R R N g (b : R[N]) := Subalgebra.centerCongr_apply_coe _ _
  rw [blockCovers_iff, blockCovers_iff, hc]
  apply not_congr
  have hcomm : Commute (of R G g) (B : R[G]) := Subalgebra.mem_center_iff.mp B.property _
  rw [← hu.mul_left_eq_zero, mul_assoc, ← of_mul_mapDomain_subtype R,
    ← hcomm.left_comm, hu.mul_right_eq_zero]

/-- The stabilizer is detected by commutation inside the ambient group algebra. -/
theorem mem_blockStabilizer_iff_commute :
    g ∈ blockStabilizer b ↔ Commute (of R G g) (mapDomain N.subtype (b : R[N])) := by
  rw [mem_blockStabilizer_iff, commute_iff_eq, of_mul_mapDomain_subtype R,
    (Group.isUnit g).map (of R G) |>.mul_left_inj, (mapDomain_injective N.subtype_injective).eq_iff]

/-- The normal subgroup stabilizes each of its blocks. -/
theorem le_blockStabilizer (b : Subalgebra.center R R[N]) : N ≤ blockStabilizer b := by
  intro g hg
  rw [mem_blockStabilizer_iff_commute, commute_iff_eq]
  have h := congrArg (mapDomain N.subtype)
    (Subalgebra.mem_center_iff.mp b.property (of R N ⟨g, hg⟩))
  rw [mapDomain_mul, mapDomain_mul] at h
  simpa [of_apply] using h

/-- Extending coefficients preserves the full stabilizer, even for a central element
which splits into several blocks after extension. -/
theorem blockStabilizer_centerMapRingHom {φ : R →+* S} (hφ : Function.Injective φ)
    (b : Subalgebra.center R R[N]) :
    blockStabilizer (centerMapRingHom N φ b) = blockStabilizer b := by
  ext g
  rw [mem_blockStabilizer_iff_commute, mem_blockStabilizer_iff_commute,
    commute_iff_eq, commute_iff_eq, ← (mapRingHom_injective (M := G) hφ).eq_iff]
  simp [mapRingHom_mapDomain, of_apply]

end Stabilizer

section Orthogonality

variable {R G : Type*} [CommRing R] [Group G] {N : Subgroup G} [N.Normal]
  {b : Subalgebra.center R R[N]} {g : G}

/-- A subgroup block has nonzero product with its conjugate exactly at the elements of
its stabilizer. -/
theorem IsBlockIdempotent.mul_conjNormalAlgAut_ne_zero_iff (hb : IsBlockIdempotent b) :
    (b : R[N]) * conjNormalAlgAut R R N g (b : R[N]) ≠ 0 ↔ g ∈ blockStabilizer b := by
  let σ : MulAut N := MulAut.conjNormal g
  let c := Subalgebra.centerCongr (_root_.MonoidAlgebra.domCongr R R σ) b
  have hc : IsBlockIdempotent c := hb.domCongr σ
  have hcoe : (c : R[N]) = conjNormalAlgAut R R N g (b : R[N]) := by
    rw [conjNormalAlgAut_apply]
    exact Subalgebra.centerCongr_apply_coe _ _
  have heq : b * c ≠ 0 ↔ c = b := by
    refine ⟨fun h ↦ (hb.eq_of_commute_of_mul_ne_zero hc (Commute.all _ _) h).symm, ?_⟩
    intro h
    rw [h, hb.isIdempotentElem.eq]
    exact hb.ne_zero
  rw [mem_blockStabilizer_iff, ← hcoe, ← Subalgebra.coe_mul, ← Subtype.ext_iff]
  exact (Subalgebra.coe_eq_zero (x := b * c)).not.trans heq

/-- The corner cut out by a subgroup block kills exactly the group elements outside
its stabilizer. This is the support calculation for Fong–Reynolds induction. -/
theorem IsBlockIdempotent.mul_of_mul_ne_zero_iff_mem_blockStabilizer
    (hb : IsBlockIdempotent b) :
    mapDomain N.subtype (b : R[N]) * of R G g * mapDomain N.subtype (b : R[N]) ≠ 0 ↔
      g ∈ blockStabilizer b := by
  rw [mul_assoc, of_mul_mapDomain_subtype R, ← mul_assoc, ← mapDomain_mul,
    ← hb.mul_conjNormalAlgAut_ne_zero_iff, ← mapDomainRingHom_apply]
  exact ((Group.isUnit g).map (of R G)).mul_left_eq_zero.not.trans
    (map_ne_zero_iff (mapDomainRingHom R N.subtype) (mapDomain_injective N.subtype_injective))

end Orthogonality

/-- Reduction modulo an ideal in the Jacobson radical preserves the stabilizer of
every central idempotent of the normal subgroup algebra. -/
theorem blockStabilizer_centerMapRingHom_of_ker_le_jacobson
    {R S G : Type*} [CommRing R] [CommSemiring S] [Group G] {N : Subgroup G} [N.Normal]
    {φ : R →+* S} (hφ : RingHom.ker φ ≤ Ring.jacobson R)
    {b : Subalgebra.center R R[N]} (hb : IsIdempotentElem b) :
    blockStabilizer (centerMapRingHom N φ b) = blockStabilizer b := by
  ext g
  have he : IsIdempotentElem (b : R[N]) := hb.map (Subalgebra.center R R[N]).val
  simp only [mem_blockStabilizer_iff, coe_centerMapRingHom, conjNormalAlgAut_apply,
    domCongr_eq_mapDomainRingHom, mapDomainRingHom_apply, ← mapRingHom_mapDomain]
  have hc := he.map (mapDomainRingHom R (MulAut.conjNormal g : MulAut N).toMonoidHom)
  rw [mapDomainRingHom_apply] at hc
  exact hc.mapRingHom_inj_of_commute hφ he (Subalgebra.mem_center_iff.mp b.property _)

end TauCeti
