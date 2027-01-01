/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Subrepresentation
public import TauCeti.Algebra.MonoidAlgebra.Conjugation
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent

/-!
# Covering and stabilizers of blocks of a normal subgroup

Let `N` be a normal subgroup of a group `G` and `R` a commutative ring. The group `G` acts by
conjugation on `R[N]`, hence permutes the block idempotents of `R[N]`. The sum of the block
idempotents in the `G`-orbit of `b` is a central idempotent of `R[G]`
(`TauCeti.blockOrbitSum`), and a block `B` of `R[G]` **covers** `b` if it lies below this sum
(`TauCeti.BlockCovers`).

For a finite normal subgroup `N`:

* `B` covers `b` exactly when `B b ≠ 0`;
* the blocks of `R[N]` covered by `B` form exactly one orbit under conjugation by `G`, when `R`
  embeds in a Noetherian commutative ring, for instance when `R` is a domain;
* if `G` is finite, every block of `R[N]` is covered by some block of `R[G]`, for the same rings
  `R`;
* for a nonzero representation `V` in `B` over a field, `B` covers `b` exactly when some irreducible
  subrepresentation of the restriction of `V` to `N` lies in `b`, and exactly when every irreducible
  subrepresentation lies in a `G`-conjugate of `b`. In particular this holds for `V` irreducible,
  both in characteristic zero and in characteristic `p`, since `R` only maps to the field.

The stabilizer of `b` consists of the elements of `G` that commute with its idempotent in `R[G]`.
Covering and the stabilizer are the two conditions that select the blocks on either side of the
Fong–Reynolds correspondence. Both can be checked after extending coefficients, or after reducing
modulo an ideal in the Jacobson radical. In particular they agree for blocks over a local ring and
their images over its residue field.

## Main definitions

* `TauCeti.blockOrbitSum b`: the sum of the `G`-orbit of `b`, as an element of the centre of `R[G]`.
* `TauCeti.BlockCovers B b`: the block `B` of `R[G]` covers the block `b` of `R[N]`.
* `TauCeti.blockStabilizer b`: the stabilizer of `b` in `G` under conjugation.

## Main results

* `TauCeti.IsBlockIdempotent.orthogonalIdempotents_range_conjCenter`: the distinct conjugates of a
  block are orthogonal idempotents.
* `TauCeti.IsBlockIdempotent.isIdempotentElem_blockOrbitSum`: the orbit sum of a block is an
  idempotent.
* `TauCeti.blockOrbitSum_eq_sum_blockCovers`: it is the sum of the blocks that cover `b`.
* `TauCeti.IsBlockIdempotent.blockCovers_iff_mul_ne_zero`: `B` covers `b` if and only if `B b ≠ 0`.
* `TauCeti.BlockCovers.exists_conjCenter_eq`, `TauCeti.IsBlockIdempotent.exists_blockCovers_right`,
  `TauCeti.IsBlockIdempotent.exists_blockCovers_left`: `B` covers the blocks of exactly one orbit,
  and every block is covered.
* `TauCeti.blockCovers_iff_exists_isAtom`, `TauCeti.blockCovers_iff_forall_isAtom`: covering, read
  from the irreducible subrepresentations of the restriction to `N`.
* `TauCeti.blockCovers_principalBlockIdempotent_iff`,
  `TauCeti.blockCovers_principalBlockIdempotent_iff_mul_groupAlgebraSubgroupAverage`: the blocks
  covering the principal block of `k[N]` are those below its idempotent, which is
  `|N|⁻¹ ∑_{n ∈ N} n` if `|N|` is nonzero in `k`.
* `TauCeti.blockCovers_centerMapRingHom_iff`,
  `TauCeti.blockCovers_centerMapRingHom_iff_of_ker_le_jacobson`: covering is preserved and reflected
  by injective changes of coefficients, and by those whose kernel lies in the Jacobson radical.
* `TauCeti.centerMapRingHom_mul_mapDomain_eq_zero_iff`,
  `TauCeti.centerMapRingHom_mul_mapDomain_eq_zero_iff_of_ker_le_jacobson`: the same for the
  condition `B b ≠ 0`, along any homomorphism of monoids.
* `TauCeti.blockStabilizer_centerMapRingHom`,
  `TauCeti.blockStabilizer_centerMapRingHom_of_ker_le_jacobson`: these changes of coefficients
  preserve the stabilizer.
* `TauCeti.IsBlockIdempotent.mul_of_mul_ne_zero_iff_mem_blockStabilizer`: `b g b ≠ 0` if and only if
  `g` stabilizes `b`.

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Definition 7.3 and Problem 7.4, p. 44, and Theorem 7.7, p. 45.
* B. Sambale, *Blocks of Finite Groups and Their Invariants*, Definition 1.16 and Theorem 1.19.
-/

public section

open MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

section Conj

variable {R : Type*} [CommSemiring R]

/-- **Conjugation permutes the blocks of a normal subgroup.** -/
theorem IsBlockIdempotent.conjCenter {b : Subalgebra.center R R[N]} (hb : IsBlockIdempotent b)
    (g : G) : IsBlockIdempotent (conjCenter R R N g b) := by
  rw [conjCenter_apply]
  exact hb.domCongr _

/-- The orbit of `conjCenter R R N g b` is the orbit of `b`. -/
private theorem range_conjCenter_conjCenter (g : G) (b : Subalgebra.center R R[N]) :
    (Set.range fun h ↦ conjCenter R R N h (conjCenter R R N g b)) =
      Set.range fun h ↦ conjCenter R R N h b := by
  simp_rw [conjCenter_conjCenter]
  exact (Equiv.mulRight g).surjective.range_comp fun h ↦ conjCenter R R N h b

/-- Conjugation fixes the sum over an orbit. -/
private theorem conjCenter_finsum_orbit (g : G) (b : Subalgebra.center R R[N]) :
    conjCenter R R N g (∑ᶠ c ∈ Set.range fun h ↦ conjCenter R R N h b, c) =
      ∑ᶠ c ∈ Set.range fun h ↦ conjCenter R R N h b, c := by
  simp_rw [AddEquivClass.map_finsum]
  refine finsum_mem_eq_of_bijOn (conjCenter R R N g)
    ⟨?_, (conjCenter R R N g).injective.injOn, ?_⟩ fun _ _ ↦ rfl
  · rintro - ⟨h, rfl⟩
    exact ⟨g * h, (conjCenter_conjCenter g h b).symm⟩
  · rintro - ⟨h, rfl⟩
    exact ⟨_, ⟨g⁻¹ * h, rfl⟩, by rw [conjCenter_conjCenter, mul_inv_cancel_left]⟩

/-- **The sum of the conjugates of a block**, in the centre of `R[G]`. For a block idempotent `b` of
`R[N]`, this is the sum of the distinct `G`-conjugates of `b`; it is `0` if there are infinitely
many. -/
noncomputable def blockOrbitSum (b : Subalgebra.center R R[N]) : Subalgebra.center R R[G] :=
  ⟨mapDomain N.subtype (∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c :
    Subalgebra.center R R[N]), by
    rw [← conjInvariants_top, mem_conjInvariants_iff_commute]
    intro g _
    rw [of_mul_mapDomain_subtype R, ← coe_conjCenter, conjCenter_finsum_orbit]⟩

theorem coe_blockOrbitSum (b : Subalgebra.center R R[N]) :
    (blockOrbitSum b : R[G]) = mapDomain N.subtype
      (∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c : Subalgebra.center R R[N]) := (rfl)

/-- The orbit sum depends only on the orbit. -/
@[simp]
theorem blockOrbitSum_conjCenter (g : G) (b : Subalgebra.center R R[N]) :
    blockOrbitSum (conjCenter R R N g b) = blockOrbitSum b :=
  Subtype.ext <| by
    rw [coe_blockOrbitSum, coe_blockOrbitSum, range_conjCenter_conjCenter]

/-- The orbit sum of an element fixed by conjugation is that element. -/
theorem coe_blockOrbitSum_of_forall_conjCenter_eq {b : Subalgebra.center R R[N]}
    (h : ∀ g : G, conjCenter R R N g b = b) :
    (blockOrbitSum b : R[G]) = mapDomain N.subtype (b : R[N]) := by
  simp only [coe_blockOrbitSum, h, Set.range_const, finsum_mem_singleton]

/-- The orbit sum of `1` is `1`. -/
@[simp]
theorem blockOrbitSum_one : blockOrbitSum (1 : Subalgebra.center R R[N]) = 1 := Subtype.ext <| by
  rw [coe_blockOrbitSum_of_forall_conjCenter_eq fun g ↦ map_one _]
  rw [OneMemClass.coe_one, OneMemClass.coe_one, ← mapDomainRingHom_apply, map_one]

/-- **Covering of blocks** (Martínez, Definition 7.3): a block idempotent `B` of `R[G]` covers a
block idempotent `b` of `R[N]`, for `N` normal in `G`, if it lies below the sum of the
`G`-conjugates of `b`. -/
def BlockCovers (B : Subalgebra.center R R[G]) (b : Subalgebra.center R R[N]) : Prop :=
  B * blockOrbitSum b = B

theorem blockCovers_iff {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]} :
    BlockCovers B b ↔ B * blockOrbitSum b = B := Iff.rfl

/-- If `R[N]` has the single block `1`, for instance if `N` is trivial, every block of `R[G]` covers
it. -/
@[simp]
theorem blockCovers_one (B : Subalgebra.center R R[G]) :
    BlockCovers B (1 : Subalgebra.center R R[N]) := by
  rw [blockCovers_iff, blockOrbitSum_one, mul_one]

/-- A block covers all the conjugates of a block that it covers. -/
@[simp]
theorem blockCovers_conjCenter_iff {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]}
    (g : G) : BlockCovers B (conjCenter R R N g b) ↔ BlockCovers B b := by
  rw [blockCovers_iff, blockCovers_iff, blockOrbitSum_conjCenter]

/-- Whether the product of a central element `B` of `R[G]` with a central element `b` of `R[N]`
vanishes depends only on the conjugacy orbit of `b`. -/
theorem mul_mapDomain_conjCenter_eq_zero_iff {B : Subalgebra.center R R[G]}
    {b : Subalgebra.center R R[N]} (g : G) :
    (B : R[G]) * mapDomain N.subtype (conjCenter R R N g b : R[N]) = 0 ↔
      (B : R[G]) * mapDomain N.subtype (b : R[N]) = 0 := by
  have hu := (Group.isUnit g).map (of R G)
  have hcomm : Commute (of R G g) (B : R[G]) := Subalgebra.mem_center_iff.mp B.property _
  rw [← hu.mul_left_eq_zero, mul_assoc, coe_conjCenter, ← of_mul_mapDomain_subtype R,
    ← hcomm.left_comm, hu.mul_right_eq_zero]

end Conj

section Ring

variable {R : Type*} [CommRing R] {b : Subalgebra.center R R[N]}

/-- **The distinct conjugates of a block are orthogonal idempotents.** With
`MonoidAlgebra.finite_range_conjCenter` this gives the sum in `TauCeti.coe_blockOrbitSum` as a
finite sum of orthogonal idempotents. -/
theorem IsBlockIdempotent.orthogonalIdempotents_range_conjCenter (hb : IsBlockIdempotent b) :
    OrthogonalIdempotents ((↑) : (Set.range fun g : G ↦ MonoidAlgebra.conjCenter R R N g b) →
      Subalgebra.center R R[N]) := by
  have hc (c : Set.range fun g : G ↦ MonoidAlgebra.conjCenter R R N g b) :
      IsBlockIdempotent (c : Subalgebra.center R R[N]) := by
    obtain ⟨_, g, rfl⟩ := c
    exact hb.conjCenter g
  exact ⟨fun c ↦ (hc c).isIdempotentElem, fun c d hcd ↦
    (hc c).mul_eq_zero_of_ne (hc d) (Commute.all _ _) (Subtype.coe_injective.ne hcd)⟩

end Ring

section Finite

variable {R : Type*} [CommRing R] [Finite N] {B : Subalgebra.center R R[G]}
  {b b' : Subalgebra.center R R[N]}

/-- An additive map that vanishes on an orbit vanishes on the sum over the orbit. -/
private theorem map_finsum_orbit_eq_zero {M : Type*} [AddCommMonoid M]
    (φ : Subalgebra.center R R[N] →+ M) (h : ∀ g : G, φ (conjCenter R R N g b) = 0) :
    φ (∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c) = 0 := by
  rw [φ.map_finsum_mem _ (finite_range_conjCenter b)]
  exact finsum_mem_eq_zero_of_forall_eq_zero (Set.forall_mem_range.2 h)

omit [Finite N] in
/-- The sum over an orbit as a sum over a finite type. -/
private theorem finsum_orbit_eq_sum (b : Subalgebra.center R R[N])
    [Fintype (Set.range fun g ↦ conjCenter R R N g b)] :
    ∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c =
      ∑ c : Set.range fun g ↦ conjCenter R R N g b, (c : Subalgebra.center R R[N]) := by
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]

/-- In `R[G]`, a block `b` of `R[N]` lies below its orbit sum. -/
theorem IsBlockIdempotent.blockOrbitSum_mul_mapDomain (hb : IsBlockIdempotent b) :
    (blockOrbitSum b : R[G]) * mapDomain N.subtype (b : R[N]) =
      mapDomain N.subtype (b : R[N]) := by
  have := (finite_range_conjCenter b).fintype
  rw [coe_blockOrbitSum, ← mapDomain_mul, ← Subalgebra.coe_mul, finsum_orbit_eq_sum, mul_comm]
  exact congrArg (fun c : Subalgebra.center R R[N] ↦ mapDomain N.subtype (c : R[N])) <|
    hb.orthogonalIdempotents_range_conjCenter.mul_sum_of_mem (i := ⟨b, 1, conjCenter_one b⟩)
      (Finset.mem_univ _)

/-- In `R[G]`, the orbit sum of a block `b` annihilates the blocks of `R[N]` that are not conjugate
to `b`. -/
theorem IsBlockIdempotent.blockOrbitSum_mul_mapDomain_eq_zero (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (h : ∀ g : G, MonoidAlgebra.conjCenter R R N g b ≠ b') :
    (blockOrbitSum b : R[G]) * mapDomain N.subtype (b' : R[N]) = 0 := by
  have h0 : (∑ᶠ c ∈ Set.range fun g ↦ MonoidAlgebra.conjCenter R R N g b, c) * b' = 0 :=
    map_finsum_orbit_eq_zero (AddMonoidHom.mulRight b') fun g ↦
      (hb.conjCenter g).mul_eq_zero_of_ne hb' (Commute.all _ _) (h g)
  rw [coe_blockOrbitSum, ← mapDomain_mul, ← Subalgebra.coe_mul, h0, ZeroMemClass.coe_zero,
    mapDomain_zero]

/-- **The orbit sum of a block is an idempotent.** -/
theorem IsBlockIdempotent.isIdempotentElem_blockOrbitSum (hb : IsBlockIdempotent b) :
    IsIdempotentElem (blockOrbitSum b) := by
  have := (finite_range_conjCenter b).fintype
  have h := ((hb.orthogonalIdempotents_range_conjCenter.isIdempotentElem_sum (s := Finset.univ)).map
    (Subalgebra.center R R[N]).val).map (mapDomainRingHom R N.subtype)
  rw [← finsum_orbit_eq_sum, Subalgebra.coe_val, mapDomainRingHom_apply, ← coe_blockOrbitSum] at h
  exact Subtype.ext <| by rw [Subalgebra.coe_mul, h.eq]

/-- **The orbit sum is the sum of the blocks that cover `b`**, for a complete family `B i` of
orthogonal block idempotents of `R[G]`. -/
theorem blockOrbitSum_eq_sum_blockCovers (hb : IsBlockIdempotent b) {ι : Type*} [Fintype ι]
    {B : ι → Subalgebra.center R R[G]} (hB : CompleteOrthogonalIdempotents B)
    (hBp : ∀ i, IsBlockIdempotent (B i)) [DecidablePred fun i ↦ BlockCovers (B i) b] :
    blockOrbitSum b = ∑ i with BlockCovers (B i) b, B i := by
  classical
  simp_rw [blockCovers_iff]
  exact hB.eq_sum_filter_of_isIdempotentElem hBp hb.isIdempotentElem_blockOrbitSum

/-- **A block `B` covers `b` if and only if `B b ≠ 0`** in `R[G]`. -/
theorem IsBlockIdempotent.blockCovers_iff_mul_ne_zero (hB : IsBlockIdempotent B)
    (hb : IsBlockIdempotent b) :
    BlockCovers B b ↔ (B : R[G]) * mapDomain N.subtype (b : R[N]) ≠ 0 := by
  constructor
  · intro h h0
    let φ : Subalgebra.center R R[N] →+ R[G] := (AddMonoidHom.mulLeft (B : R[G])).comp
      ((mapDomainRingHom R N.subtype : R[N] →+ R[G]).comp
        ((Subalgebra.center R R[N]).val : Subalgebra.center R R[N] →+ R[N]))
    have hφ (c : Subalgebra.center R R[N]) :
        φ c = (B : R[G]) * mapDomain N.subtype (c : R[N]) := by simp [φ]
    refine hB.ne_zero ((blockCovers_iff.1 h).symm.trans (Subtype.ext ?_))
    rw [Subalgebra.coe_mul, coe_blockOrbitSum, ← hφ, ZeroMemClass.coe_zero]
    -- Conjugating `B b = 0` gives `B c = 0` for every conjugate `c` of `b`.
    exact map_finsum_orbit_eq_zero φ fun g ↦
      (hφ _).trans ((mul_mapDomain_conjCenter_eq_zero_iff g).2 h0)
  · intro h
    refine (hB.mul_eq_zero_or_eq_of_commute hb.isIdempotentElem_blockOrbitSum
      (Commute.all _ _)).resolve_left fun h0 ↦ h ?_
    rw [← hb.blockOrbitSum_mul_mapDomain, ← mul_assoc, ← Subalgebra.coe_mul, h0,
      ZeroMemClass.coe_zero, zero_mul]

/-- **A block covers only one orbit**: two blocks of `R[N]` covered by the same block of `R[G]` are
conjugate. -/
theorem BlockCovers.exists_conjCenter_eq (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (h : BlockCovers B b) (h' : BlockCovers B b') :
    ∃ g : G, conjCenter R R N g b = b' := by
  by_contra! hne
  refine (hB.blockCovers_iff_mul_ne_zero hb').1 h' ?_
  rw [← blockCovers_iff.1 h, Subalgebra.coe_mul, mul_assoc,
    hb.blockOrbitSum_mul_mapDomain_eq_zero hb' hne, mul_zero]

end Finite

section Coefficients

/-- A coefficient map with trivial kernel preserves and reflects the vanishing of the product of two
central elements along a homomorphism of monoids. -/
theorem centerMapRingHom_mul_mapDomain_eq_zero_iff {R S G H : Type*} [CommSemiring R]
    [CommSemiring S] [Monoid G] [Monoid H] {φ : R →+* S} (hφ : RingHom.ker φ = ⊥) {f : H →* G}
    {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[H]} :
    (centerMapRingHom G φ B : S[G]) * mapDomain f (centerMapRingHom H φ b : S[H]) = 0 ↔
      (B : R[G]) * mapDomain f (b : R[H]) = 0 := by
  simp only [coe_centerMapRingHom, ← mapRingHom_mapDomain, ← map_mul]
  rw [← RingHom.mem_ker, ker_mapRingHom, hφ, Ideal.map_bot, Ideal.mem_bot]

/-- The vanishing of the product of two central idempotents along a homomorphism of monoids can be
read modulo any ideal in the Jacobson radical. This includes reduction of lifted blocks to the
residue field of a local ring. -/
theorem centerMapRingHom_mul_mapDomain_eq_zero_iff_of_ker_le_jacobson
    {R S G H : Type*} [CommRing R] [CommSemiring S] [Monoid G] [Monoid H]
    {φ : R →+* S} (hφ : RingHom.ker φ ≤ Ring.jacobson R)
    {f : H →* G} {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[H]}
    (hB : IsIdempotentElem B) (hb : IsIdempotentElem b) :
    (centerMapRingHom G φ B : S[G]) * mapDomain f (centerMapRingHom H φ b : S[H]) = 0 ↔
      (B : R[G]) * mapDomain f (b : R[H]) = 0 := by
  simp only [coe_centerMapRingHom, ← mapRingHom_mapDomain, ← map_mul]
  have he : IsIdempotentElem ((B : R[G]) * mapDomain f (b : R[H])) := by
    rw [← mapDomainRingHom_apply]
    exact IsIdempotentElem.mul_of_commute (Subalgebra.mem_center_iff.mp B.property _).symm
      (hB.map (Subalgebra.center R R[G]).val)
      ((hb.map (Subalgebra.center R R[H]).val).map _)
  exact he.mapRingHom_eq_zero_iff_of_ker_le_jacobson hφ

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {φ : R →+* S}
  {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]}

/-- Conjugation on the centre commutes with changes of coefficients. -/
theorem centerMapRingHom_conjCenter (φ : R →+* S) (g : G) (b : Subalgebra.center R R[N]) :
    centerMapRingHom N φ (conjCenter R R N g b) = conjCenter S S N g (centerMapRingHom N φ b) :=
  Subtype.ext <| by
    simp only [coe_centerMapRingHom, coe_conjCenter, conjNormalAlgAut_apply, mapRingHom_domCongr]

/-- A change of coefficients that separates the conjugates of `b` commutes with the orbit sum. -/
private theorem centerMapRingHom_blockOrbitSum_of_injOn
    (h : Set.InjOn (centerMapRingHom N φ) (Set.range fun g : G ↦ conjCenter R R N g b)) :
    centerMapRingHom G φ (blockOrbitSum b) = blockOrbitSum (centerMapRingHom N φ b) := by
  have hr : (Set.range fun g : G ↦ conjCenter S S N g (centerMapRingHom N φ b)) =
      centerMapRingHom N φ '' Set.range fun g : G ↦ conjCenter R R N g b := by
    simp_rw [← Set.range_comp, Function.comp_def, centerMapRingHom_conjCenter]
  refine Subtype.ext ?_
  rw [coe_centerMapRingHom, coe_blockOrbitSum, coe_blockOrbitSum, mapRingHom_mapDomain,
    ← coe_centerMapRingHom, hr, finsum_mem_image h]
  congr 2
  obtain hs | hs := (Set.range fun g : G ↦ conjCenter R R N g b).finite_or_infinite
  · exact AddMonoidHom.map_finsum_mem _
      (centerMapRingHom N φ : Subalgebra.center R R[N] →+ Subalgebra.center S S[N]) hs
  · -- At most one conjugate maps to zero, so both sums have infinite support, hence are zero.
    have hz : ((Set.range fun g : G ↦ conjCenter R R N g b) ∩
        {c | centerMapRingHom N φ c = 0}).Finite :=
      Set.Subsingleton.finite fun x hx y hy ↦ h hx.1 hy.1 (hx.2.trans hy.2.symm)
    have hi := hs.sdiff hz
    rw [finsum_mem_eq_zero_of_infinite, finsum_mem_eq_zero_of_infinite, map_zero]
    · refine hi.mono ?_
      exact fun c hc ↦ ⟨hc.1, fun h0 ↦ hc.2 ⟨hc.1, h0⟩⟩
    · refine hi.mono ?_
      exact fun c hc ↦ ⟨hc.1, fun h0 ↦ hc.2 ⟨hc.1, (congrArg _ h0).trans (map_zero _)⟩⟩

/-- Injective changes of coefficients commute with the orbit sum. -/
theorem centerMapRingHom_blockOrbitSum (hφ : Function.Injective φ)
    (b : Subalgebra.center R R[N]) :
    centerMapRingHom G φ (blockOrbitSum b) = blockOrbitSum (centerMapRingHom N φ b) :=
  centerMapRingHom_blockOrbitSum_of_injOn (centerMapRingHom_injective _ hφ).injOn

/-- **Injective changes of coefficients preserve and reflect covering**, even for central elements
which split into several blocks after extension. -/
theorem blockCovers_centerMapRingHom_iff (hφ : Function.Injective φ) :
    BlockCovers (centerMapRingHom G φ B) (centerMapRingHom N φ b) ↔ BlockCovers B b := by
  rw [blockCovers_iff, blockCovers_iff, ← centerMapRingHom_blockOrbitSum hφ, ← map_mul,
    (centerMapRingHom_injective _ hφ).eq_iff]

end Semiring

section Ring

variable {R S : Type*} [CommRing R] [CommSemiring S] {φ : R →+* S}
  {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]}

/-- A change of coefficients with kernel in the Jacobson radical is injective on central
idempotents. -/
private theorem centerMapRingHom_inj_of_ker_le_jacobson {M : Type*} [Monoid M]
    (hφ : RingHom.ker φ ≤ Ring.jacobson R) {x y : Subalgebra.center R R[M]}
    (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) :
    centerMapRingHom M φ x = centerMapRingHom M φ y ↔ x = y := by
  rw [Subtype.ext_iff, coe_centerMapRingHom, coe_centerMapRingHom, Subtype.ext_iff (a1 := x)]
  exact (hx.map (Subalgebra.center R R[M]).val).mapRingHom_inj_of_commute hφ
    (hy.map (Subalgebra.center R R[M]).val) (Subalgebra.mem_center_iff.mp y.property _)

/-- Changes of coefficients with kernel in the Jacobson radical commute with the orbit sum of a
central idempotent. -/
theorem centerMapRingHom_blockOrbitSum_of_ker_le_jacobson (hφ : RingHom.ker φ ≤ Ring.jacobson R)
    (hb : IsIdempotentElem b) :
    centerMapRingHom G φ (blockOrbitSum b) = blockOrbitSum (centerMapRingHom N φ b) := by
  refine centerMapRingHom_blockOrbitSum_of_injOn ?_
  rintro - ⟨g, rfl⟩ - ⟨h, rfl⟩ hgh
  exact (centerMapRingHom_inj_of_ker_le_jacobson hφ (hb.map _) (hb.map _)).1 hgh

/-- **Covering can be read modulo any ideal in the Jacobson radical.** This includes reduction of
lifted blocks to the residue field of a local ring. -/
theorem blockCovers_centerMapRingHom_iff_of_ker_le_jacobson [Finite N]
    (hφ : RingHom.ker φ ≤ Ring.jacobson R) (hB : IsIdempotentElem B) (hb : IsBlockIdempotent b) :
    BlockCovers (centerMapRingHom G φ B) (centerMapRingHom N φ b) ↔ BlockCovers B b := by
  rw [blockCovers_iff, blockCovers_iff,
    ← centerMapRingHom_blockOrbitSum_of_ker_le_jacobson hφ hb.isIdempotentElem, ← map_mul,
    centerMapRingHom_inj_of_ker_le_jacobson hφ (hB.mul hb.isIdempotentElem_blockOrbitSum) hB]

end Ring

end Coefficients

section Existence

variable {R : Type*} [CommRing R]

/-- In a complete orthogonal family of block idempotents of `R[N]`, some member is covered by a
given block of `R[G]`. -/
theorem IsBlockIdempotent.exists_blockCovers_right_of_completeOrthogonalIdempotents [Finite N]
    {B : Subalgebra.center R R[G]} (hB : IsBlockIdempotent B) {ι : Type*} [Fintype ι]
    {b : ι → Subalgebra.center R R[N]} (hb : CompleteOrthogonalIdempotents b)
    (hbp : ∀ i, IsBlockIdempotent (b i)) : ∃ i, BlockCovers B (b i) := by
  by_contra! h
  refine hB.ne_zero (Subtype.ext ?_)
  -- `B` is the sum of the products `B * b i`, which are all `0`.
  have hsum : ∑ i, mapDomainRingHom R N.subtype (b i : R[N]) = 1 := by
    rw [← map_sum, ← AddSubmonoidClass.coe_finsetSum, hb.complete, OneMemClass.coe_one, map_one]
  rw [← mul_one (B : R[G]), ← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mapDomainRingHom_apply]
  exact not_not.1 fun h0 ↦ h i ((hB.blockCovers_iff_mul_ne_zero (hbp i)).2 h0)

/-- In a complete orthogonal family of block idempotents of `R[G]`, some member covers a given block
of `R[N]`. -/
theorem IsBlockIdempotent.exists_blockCovers_left_of_completeOrthogonalIdempotents [Finite N]
    {b : Subalgebra.center R R[N]} (hb : IsBlockIdempotent b) {ι : Type*} [Fintype ι]
    {B : ι → Subalgebra.center R R[G]} (hB : CompleteOrthogonalIdempotents B)
    (hBp : ∀ i, IsBlockIdempotent (B i)) : ∃ i, BlockCovers (B i) b := by
  by_contra! h
  -- `b` is the sum of the products `B i * b`, which are all `0`.
  have h0 : mapDomain N.subtype (b : R[N]) = 0 := by
    rw [← one_mul (mapDomain N.subtype (b : R[N])),
      ← OneMemClass.coe_one (Subalgebra.center R R[G]), ← hB.complete,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦
      not_not.1 fun h0 ↦ h i (((hBp i).blockCovers_iff_mul_ne_zero hb).2 h0)
  exact hb.ne_zero <| Subtype.ext <|
    mapDomain_injective N.subtype_injective (h0.trans (mapDomain_zero _).symm)

variable {K : Type*} [CommRing K] [IsNoetherianRing K] {f : R →+* K}

/-- **Every block of `R[G]` covers a block of `R[N]`**, if `R` embeds in a Noetherian
commutative ring `K`: for instance if `R` is a domain, with `K` its fraction field, or if `R` is
Noetherian, with `K = R`. -/
theorem IsBlockIdempotent.exists_blockCovers_right (hf : Function.Injective f) (N : Subgroup G)
    [N.Normal] [Finite N] {B : Subalgebra.center R R[G]} (hB : IsBlockIdempotent B) :
    ∃ b : Subalgebra.center R R[N], IsBlockIdempotent b ∧ BlockCovers B b :=
  let ⟨_, b, hb, hbp⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent_of_injective N hf
  let ⟨i, hi⟩ := hB.exists_blockCovers_right_of_completeOrthogonalIdempotents hb hbp
  ⟨b i, hbp i, hi⟩

/-- **Every block of `R[N]` is covered by a block of `R[G]`**, if `R` embeds in a Noetherian
commutative ring `K`: for instance if `R` is a domain, with `K` its fraction field, or if `R` is
Noetherian, with `K = R`. -/
theorem IsBlockIdempotent.exists_blockCovers_left [Finite G] (hf : Function.Injective f)
    {b : Subalgebra.center R R[N]} (hb : IsBlockIdempotent b) :
    ∃ B : Subalgebra.center R R[G], IsBlockIdempotent B ∧ BlockCovers B b :=
  let ⟨_, B, hB, hBp⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent_of_injective G hf
  let ⟨i, hi⟩ := hb.exists_blockCovers_left_of_completeOrthogonalIdempotents hB hBp
  ⟨B i, hBp i, hi⟩

end Existence

section Representation

variable {R k V : Type*} [CommRing R] [Field k] [Algebra R k] [AddCommGroup V]
  [Module k V] {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]}
  {ρ : Representation k G V}

/-- If `B` covers `b` and contains `ρ`, every irreducible constituent of the restriction of `ρ` to
`N` lies in a conjugate of `b`. -/
private theorem exists_conjCenter_of_isAtom [Finite N] (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) (h : BlockCovers B b)
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) :
    ∃ g : G, σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter R R N g b : R[N])) = 1 := by
  have hirr := Representation.isIrreducible_toRepresentation_of_isAtom hσ
  -- The orbit sum acts as `1` on `ρ`, hence on `σ`.
  have horb : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (blockOrbitSum b : R[G])) = 1 := by
    have := congrArg (fun x : Subalgebra.center R R[G] ↦
      ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (x : R[G]))) (blockCovers_iff.1 h)
    simpa only [Subalgebra.coe_mul, map_mul, hρ, one_mul] using this
  have hone : σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k)
      ((∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c : Subalgebra.center R R[N]) : R[N])) =
        1 := by
    ext v
    rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply,
      ← Representation.asAlgebraHom_mapDomain, ← mapRingHom_mapDomain, ← coe_blockOrbitSum, horb,
      one_apply_eq_self, one_apply_eq_self]
  -- Each conjugate acts on `σ` as `0` or as `1`, and not all of them act as `0`.
  by_contra! hne
  have hzero (g : G) : σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter R R N g b : R[N])) = 0 :=
    (hirr.asAlgebraHom_eq_zero_or_eq_one
      (mapRingHom_mem_center N (algebraMap R k) (conjCenter R R N g b).property)
      ((hb.conjCenter g).isIdempotentElem_val.map
        (mapRingHom N (algebraMap R k)))).resolve_right (hne g)
  have : Nontrivial σ.toSubmodule := hirr.nontrivial
  let φ : Subalgebra.center R R[N] →+ Module.End k σ.toSubmodule :=
    ((σ.toRepresentation.asAlgebraHom : k[N] →+ Module.End k σ.toSubmodule).comp
      (mapRingHom N (algebraMap R k) : R[N] →+ k[N])).comp
        ((Subalgebra.center R R[N]).val : Subalgebra.center R R[N] →+ R[N])
  have hφ (c : Subalgebra.center R R[N]) : φ c =
      σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) (c : R[N])) := by simp [φ]
  rw [← hφ] at hone
  exact one_ne_zero (α := Module.End k σ.toSubmodule) <| hone.symm.trans <|
    map_finsum_orbit_eq_zero φ fun g ↦ (hφ _).trans (hzero g)

/-- If a constituent `σ` of the restriction of `ρ` to `N` lies in the conjugate of `b` by `g`, then
its translate by `g⁻¹` lies in `b`. -/
private theorem asAlgebraHom_conjSubrep_inv {g : G} {σ : Subrepresentation (ρ.comp N.subtype)}
    (h : σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter R R N g b : R[N])) = 1) :
    (Representation.conjSubrep ρ g⁻¹ σ).toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (b : R[N])) = 1 := by
  rw [← Representation.asAlgebraHom_conjSubrep_conjNormalAlgAut_eq_one_iff (g := g),
    Representation.conjSubrep_conjSubrep_inv, conjNormalAlgAut_apply, ← mapRingHom_domCongr,
    ← conjNormalAlgAut_apply, ← coe_conjCenter]
  exact h

/-- If a block `B` contains `ρ` and some subrepresentation of the restriction of `ρ` to `N` lies in
`b`, then `B` covers `b`. -/
private theorem blockCovers_of_isAtom [Finite N] (hB : IsBlockIdempotent B)
    (hb : IsBlockIdempotent b) (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1)
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ)
    (h : σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) (b : R[N])) = 1) :
    BlockCovers B b := by
  refine (hB.blockCovers_iff_mul_ne_zero hb).2 fun h0 ↦ ?_
  have : Nontrivial σ.toSubmodule :=
    (Representation.isIrreducible_toRepresentation_of_isAtom hσ).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.toSubmodule)
  refine hv (Subtype.ext ?_)
  have h1 := σ.coe_toRepresentation_asAlgebraHom_apply (mapRingHom N (algebraMap R k) (b : R[N])) v
  have h2 := congrArg (fun x ↦ ρ.asAlgebraHom (mapRingHom G (algebraMap R k) x) (v : V)) h0
  simp only [map_mul, hρ, one_mul, map_zero, LinearMap.zero_apply] at h2
  rw [h, ← Representation.asAlgebraHom_mapDomain, ← mapRingHom_mapDomain, h2,
    one_apply_eq_self] at h1
  exact h1

variable [Finite N] [Nontrivial V]

/-- **Covering, read from one constituent.** Let `V` be a nonzero representation of `G` over a field
`k` over `R` that belongs to the block `B` of `R[G]`. Then `B` covers `b` if and only if some
irreducible subrepresentation of the restriction of `V` to `N` belongs to `b`. For `V` irreducible,
`V` is nonzero by `Representation.IsIrreducible.nontrivial`. -/
theorem blockCovers_iff_exists_isAtom (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) :
    BlockCovers B b ↔ ∃ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ ∧
      σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) (b : R[N])) = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, h⟩ ↦ blockCovers_of_isAtom hB hb hρ hσ h⟩
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom_of_finite (ρ.comp N.subtype)
  obtain ⟨g, hg⟩ := exists_conjCenter_of_isAtom hb hρ h hσ
  exact ⟨_, Representation.isAtom_conjSubrep_iff.2 hσ, asAlgebraHom_conjSubrep_inv hg⟩

/-- **Covering, read from all constituents.** Let `V` be a nonzero representation of `G` over a
field `k` over `R` that belongs to the block `B` of `R[G]`. Then `B` covers `b` if and only if every
irreducible subrepresentation of the restriction of `V` to `N` belongs to a `G`-conjugate of `b`.
For `V` irreducible, `V` is nonzero by `Representation.IsIrreducible.nontrivial`. -/
theorem blockCovers_iff_forall_isAtom (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) :
    BlockCovers B b ↔ ∀ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ → ∃ g : G,
      σ.toRepresentation.asAlgebraHom
        (mapRingHom N (algebraMap R k) (conjCenter R R N g b : R[N])) = 1 := by
  refine ⟨fun h σ hσ ↦ exists_conjCenter_of_isAtom hb hρ h hσ, fun h ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom_of_finite (ρ.comp N.subtype)
  obtain ⟨g, hg⟩ := h σ hσ
  exact (blockCovers_conjCenter_iff g).1 (blockCovers_of_isAtom hB (hb.conjCenter g) hρ hσ hg)

end Representation

section Principal

variable {k : Type*} [Field k]

/-- Conjugation fixes the principal block of a normal subgroup. -/
@[simp]
theorem conjCenter_principalBlockIdempotent [Finite N] (g : G) :
    conjCenter k k N g (principalBlockIdempotent k N) = principalBlockIdempotent k N := by
  rw [conjCenter_apply, centerCongr_domCongr_principalBlockIdempotent]

/-- **The blocks covering the principal block of `N`** are those below its idempotent. -/
theorem blockCovers_principalBlockIdempotent_iff [Finite N] {B : Subalgebra.center k k[G]} :
    BlockCovers B (principalBlockIdempotent k N) ↔
      (B : k[G]) * mapDomain N.subtype (principalBlockIdempotent k N : k[N]) = B := by
  rw [blockCovers_iff, Subtype.ext_iff, Subalgebra.coe_mul,
    coe_blockOrbitSum_of_forall_conjCenter_eq conjCenter_principalBlockIdempotent]

/-- **The blocks covering the principal block of a normal `p'`-subgroup `N`** are the blocks of
`k[G]` below `e_N = |N|⁻¹ ∑_{n ∈ N} n`. -/
theorem blockCovers_principalBlockIdempotent_iff_mul_groupAlgebraSubgroupAverage [Fintype N]
    (hk : (Nat.card N : k) ≠ 0) {B : Subalgebra.center k k[G]} :
    BlockCovers B (principalBlockIdempotent k N) ↔
      (B : k[G]) * groupAlgebraSubgroupAverage k N = B := by
  rw [blockCovers_principalBlockIdempotent_iff, mapDomain_subtype_principalBlockIdempotent hk]

end Principal

section Stabilizer

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {b : Subalgebra.center R R[N]} {g : G}

/-- The stabilizer in the ambient group of a central element of the normal subgroup algebra under
conjugation. -/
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

/-- Membership in the stabilizer, read in the centre of the normal subgroup algebra. -/
theorem mem_blockStabilizer_iff_conjCenter_eq :
    g ∈ blockStabilizer b ↔ conjCenter R R N g b = b := by
  rw [mem_blockStabilizer_iff, ← coe_conjCenter, ← Subtype.ext_iff]

@[simp]
theorem blockStabilizer_zero : blockStabilizer (0 : Subalgebra.center R R[N]) = ⊤ := by
  ext
  simp

@[simp]
theorem blockStabilizer_one : blockStabilizer (1 : Subalgebra.center R R[N]) = ⊤ := by
  ext
  simp

/-- Conjugating a subgroup block conjugates its stabilizer in the ambient group. -/
theorem blockStabilizer_conjCenter (g : G) (b : Subalgebra.center R R[N]) :
    blockStabilizer (conjCenter R R N g b) =
      (blockStabilizer b).map (MulAut.conj g).toMonoidHom := by
  let := MulAction.compHom R[N] (conjNormalAlgAut R R N)
  rw [blockStabilizer_def, coe_conjCenter, blockStabilizer_def]
  have hs (x : R[N]) : MulAction.stabilizer G x =
      (MulAction.stabilizer (R[N] ≃ₐ[R] R[N]) x).comap (conjNormalAlgAut R R N) := by
    ext
    simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.compHom_smul_def]
  simpa only [hs, MulAction.compHom_smul_def, AlgEquiv.smul_def] using
    MulAction.stabilizer_smul_eq_stabilizer_map_conj g (b : R[N])

/-- The stabilizer is detected by commutation inside the ambient group algebra. -/
theorem mem_blockStabilizer_iff_commute :
    g ∈ blockStabilizer b ↔ Commute (of R G g) (mapDomain N.subtype (b : R[N])) := by
  rw [mem_blockStabilizer_iff, commute_iff_eq, of_mul_mapDomain_subtype R,
    (Group.isUnit g).map (of R G) |>.mul_left_inj, (mapDomain_injective N.subtype_injective).eq_iff]

/-- The normal subgroup stabilizes each of its blocks. -/
theorem le_blockStabilizer (b : Subalgebra.center R R[N]) : N ≤ blockStabilizer b := fun _ hg ↦
  mem_blockStabilizer_iff_conjCenter_eq.2 (conjCenter_of_mem hg b)

/-- Extending coefficients preserves the full stabilizer, even for a central element which splits
into several blocks after extension. -/
theorem blockStabilizer_centerMapRingHom {φ : R →+* S} (hφ : Function.Injective φ)
    (b : Subalgebra.center R R[N]) :
    blockStabilizer (centerMapRingHom N φ b) = blockStabilizer b := by
  ext g
  rw [mem_blockStabilizer_iff_conjCenter_eq, mem_blockStabilizer_iff_conjCenter_eq,
    ← centerMapRingHom_conjCenter, (centerMapRingHom_injective _ hφ).eq_iff]

end Stabilizer

section StabilizerRing

variable {R : Type*} [CommRing R] {b : Subalgebra.center R R[N]} {g : G}

/-- Reduction modulo an ideal in the Jacobson radical preserves the stabilizer of every central
idempotent of the normal subgroup algebra. -/
theorem blockStabilizer_centerMapRingHom_of_ker_le_jacobson {S : Type*} [CommSemiring S]
    {φ : R →+* S} (hφ : RingHom.ker φ ≤ Ring.jacobson R) (hb : IsIdempotentElem b) :
    blockStabilizer (centerMapRingHom N φ b) = blockStabilizer b := by
  ext g
  rw [mem_blockStabilizer_iff_conjCenter_eq, mem_blockStabilizer_iff_conjCenter_eq,
    ← centerMapRingHom_conjCenter, centerMapRingHom_inj_of_ker_le_jacobson hφ (hb.map _) hb]

/-- A subgroup block has nonzero product with its conjugate exactly at the elements of its
stabilizer. -/
theorem IsBlockIdempotent.mul_conjNormalAlgAut_ne_zero_iff (hb : IsBlockIdempotent b) :
    (b : R[N]) * conjNormalAlgAut R R N g (b : R[N]) ≠ 0 ↔ g ∈ blockStabilizer b := by
  rw [mem_blockStabilizer_iff_conjCenter_eq, ← coe_conjCenter, ← Subalgebra.coe_mul, Ne,
    Subalgebra.coe_eq_zero]
  refine ⟨fun h ↦ (hb.eq_of_commute_of_mul_ne_zero (hb.conjCenter g) (Commute.all _ _) h).symm,
    fun h ↦ ?_⟩
  rw [h, hb.isIdempotentElem.eq]
  exact hb.ne_zero

/-- The corner cut out by a subgroup block kills exactly the group elements outside its stabilizer.
This is the support calculation for Fong–Reynolds induction. -/
theorem IsBlockIdempotent.mul_of_mul_ne_zero_iff_mem_blockStabilizer (hb : IsBlockIdempotent b) :
    mapDomain N.subtype (b : R[N]) * of R G g * mapDomain N.subtype (b : R[N]) ≠ 0 ↔
      g ∈ blockStabilizer b := by
  rw [mul_assoc, of_mul_mapDomain_subtype R, ← mul_assoc, ← mapDomain_mul,
    ← hb.mul_conjNormalAlgAut_ne_zero_iff, ← mapDomainRingHom_apply]
  exact ((Group.isUnit g).map (of R G)).mul_left_eq_zero.not.trans
    (map_ne_zero_iff (mapDomainRingHom R N.subtype) (mapDomain_injective N.subtype_injective))

end StabilizerRing

end TauCeti
