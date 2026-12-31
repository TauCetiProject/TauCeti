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
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent

/-!
# Covering of blocks of a normal subgroup

Let `N` be a normal subgroup of a group `G` and `R` a commutative ring. The group `G` acts by
conjugation on `R[N]`, hence permutes the block idempotents of `R[N]`. The sum of the block
idempotents in the `G`-orbit of `b` is a central idempotent of `R[G]`
(`TauCeti.blockOrbitSum`), and a block `B` of `R[G]` **covers** `b` if it lies below this sum
(`TauCeti.BlockCovers`).

For a finite normal subgroup `N`:

* `B` covers `b` exactly when `B b ≠ 0`;
* the blocks of `R[N]` covered by `B` form exactly one orbit under conjugation by `G`, when `R`
  embeds in an Artinian commutative ring, for instance when `R` is a domain;
* if `G` is finite, every block of `R[N]` is covered by some block of `R[G]`, for the same rings
  `R`;
* for a nonzero representation `V` in `B` over a field, `B` covers `b` exactly when some irreducible
  subrepresentation of the restriction of `V` to `N` lies in `b`, and exactly when every irreducible
  subrepresentation lies in a `G`-conjugate of `b`. In particular this holds for `V` irreducible,
  both in characteristic zero and in characteristic `p`, since `R` only maps to the field.

## Main definitions

* `TauCeti.blockOrbitSum b`: the sum of the `G`-orbit of `b`, as an element of the centre of `R[G]`.
* `TauCeti.BlockCovers B b`: the block `B` of `R[G]` covers the block `b` of `R[N]`.

## Main results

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

## References

* J. M. Martínez, *Modular representation theory of finite groups*, course notes, Firenze 2024,
  Definition 7.3 and Problem 7.4, p. 44, and Theorem 7.7, p. 45.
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

end Conj

section Finite

variable {R : Type*} [CommRing R] [Finite N] {B : Subalgebra.center R R[G]}
  {b b' : Subalgebra.center R R[N]}

/-- The orbit is finite because `G` acts through the finite group `MulAut N`. -/
private theorem finite_orbit (b : Subalgebra.center R R[N]) :
    (Set.range fun g ↦ conjCenter R R N g b).Finite :=
  (Set.finite_range fun σ : N ≃* N ↦ Subalgebra.centerCongr (domCongr R R σ) b).subset <|
    Set.range_subset_iff.2 fun g ↦ ⟨MulAut.conjNormal g, by rw [conjCenter_apply]⟩

/-- An additive map that vanishes on an orbit vanishes on the sum over the orbit. -/
private theorem map_finsum_orbit_eq_zero {M : Type*} [AddCommMonoid M]
    (φ : Subalgebra.center R R[N] →+ M) (h : ∀ g : G, φ (conjCenter R R N g b) = 0) :
    φ (∑ᶠ c ∈ Set.range fun g ↦ conjCenter R R N g b, c) = 0 := by
  rw [φ.map_finsum_mem _ (finite_orbit b)]
  exact finsum_mem_eq_zero_of_forall_eq_zero (Set.forall_mem_range.2 h)

omit [Finite N] in
/-- The conjugates of a block are orthogonal idempotents. -/
private theorem orthogonalIdempotents_orbit (hb : IsBlockIdempotent b) :
    OrthogonalIdempotents ((↑) : (Set.range fun g ↦ conjCenter R R N g b) →
      Subalgebra.center R R[N]) := by
  have hc (c : Set.range fun g ↦ conjCenter R R N g b) :
      IsBlockIdempotent (c : Subalgebra.center R R[N]) := by
    obtain ⟨_, g, rfl⟩ := c
    exact hb.conjCenter g
  exact ⟨fun c ↦ (hc c).isIdempotentElem, fun c d hcd ↦
    (hc c).mul_eq_zero_of_ne (hc d) (Commute.all _ _) (Subtype.coe_injective.ne hcd)⟩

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
  have := (finite_orbit b).fintype
  rw [coe_blockOrbitSum, ← mapDomain_mul, ← Subalgebra.coe_mul, finsum_orbit_eq_sum, mul_comm]
  exact congrArg (fun c : Subalgebra.center R R[N] ↦ mapDomain N.subtype (c : R[N])) <|
    (orthogonalIdempotents_orbit hb).mul_sum_of_mem (i := ⟨b, 1, conjCenter_one b⟩)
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
  have := (finite_orbit b).fintype
  have h := (((orthogonalIdempotents_orbit hb).isIdempotentElem_sum (s := Finset.univ)).map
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
    -- Conjugating `B b = 0` gives `B c = 0` for every conjugate `c` of `b`.
    have hconj (g : G) :
        (B : R[G]) * mapDomain N.subtype (MonoidAlgebra.conjCenter R R N g b : R[N]) = 0 := by
      refine ((Group.isUnit g).map (of R G)).mul_left_eq_zero.1 ?_
      calc (B : R[G]) * mapDomain N.subtype (MonoidAlgebra.conjCenter R R N g b : R[N]) * of R G g
          = B * of R G g * mapDomain N.subtype (b : R[N]) := by
            rw [mul_assoc, coe_conjCenter, ← of_mul_mapDomain_subtype, mul_assoc]
        _ = of R G g * (B * mapDomain N.subtype (b : R[N])) := by
            rw [← Subalgebra.mem_center_iff.1 B.property, mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    let φ : Subalgebra.center R R[N] →+ R[G] := (AddMonoidHom.mulLeft (B : R[G])).comp
      ((mapDomainRingHom R N.subtype : R[N] →+ R[G]).comp
        ((Subalgebra.center R R[N]).val : Subalgebra.center R R[N] →+ R[N]))
    have hφ (c : Subalgebra.center R R[N]) :
        φ c = (B : R[G]) * mapDomain N.subtype (c : R[N]) := by simp [φ]
    refine hB.ne_zero ((blockCovers_iff.1 h).symm.trans (Subtype.ext ?_))
    rw [Subalgebra.coe_mul, coe_blockOrbitSum, ← hφ, ZeroMemClass.coe_zero]
    exact map_finsum_orbit_eq_zero φ fun g ↦ (hφ _).trans (hconj g)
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

variable {K : Type*} [CommRing K] [IsArtinianRing K] {f : R →+* K}

/-- **Every block of `R[G]` covers a block of `R[N]`**, if `R` embeds in an Artinian commutative
ring `K`: for instance if `R` is a domain, with `K` its fraction field, or if `R` is Artinian, with
`K = R`. -/
theorem IsBlockIdempotent.exists_blockCovers_right (hf : Function.Injective f) (N : Subgroup G)
    [N.Normal] [Finite N] {B : Subalgebra.center R R[G]} (hB : IsBlockIdempotent B) :
    ∃ b : Subalgebra.center R R[N], IsBlockIdempotent b ∧ BlockCovers B b :=
  let ⟨_, b, hb, hbp⟩ := exists_completeOrthogonalIdempotents_isBlockIdempotent_of_injective N hf
  let ⟨i, hi⟩ := hB.exists_blockCovers_right_of_completeOrthogonalIdempotents hb hbp
  ⟨b i, hbp i, hi⟩

/-- **Every block of `R[N]` is covered by a block of `R[G]`**, if `R` embeds in an Artinian
commutative ring `K`: for instance if `R` is a domain, with `K` its fraction field, or if `R` is
Artinian, with `K = R`. -/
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

/-- A nonzero representation of a finite monoid has a minimal nonzero subrepresentation, which lies
in the span of the orbit of a nonzero vector. -/
private theorem exists_isAtom_of_finite {H : Type*} [Monoid H] [Finite H] [Nontrivial V]
    (τ : Representation k H V) : ∃ σ : Subrepresentation τ, IsAtom σ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : FiniteDimensional k (τ.cyclicSubrepresentation v).toSubmodule :=
    .of_fg (τ.fg_cyclicSubrepresentation (Set.finite_range _))
  have hne : τ.cyclicSubrepresentation v ≠ ⊥ := fun h ↦
    hv (by simpa [h] using τ.mem_cyclicSubrepresentation_self v)
  obtain ⟨σ, -, hσ⟩ := Representation.exists_isAtom_le hne
  exact ⟨σ, hσ⟩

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
  obtain ⟨σ, hσ⟩ := exists_isAtom_of_finite (ρ.comp N.subtype)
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
  obtain ⟨σ, hσ⟩ := exists_isAtom_of_finite (ρ.comp N.subtype)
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

end TauCeti
