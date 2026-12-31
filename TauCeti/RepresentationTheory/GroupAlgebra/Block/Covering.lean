/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Conjugation
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Principal
public import TauCeti.RepresentationTheory.Induction.Clifford.Basic
import TauCeti.Algebra.MonoidAlgebra.Augmentation.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Block.Domain
import TauCeti.RepresentationTheory.GroupAlgebra.RelativeTrace
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Irreducible.CentralIdempotent
import TauCeti.RingTheory.Idempotents.Primitive.Central

/-!
# Covering of blocks of a normal subgroup

Let `N` be a normal subgroup of a group `G` and `R` a commutative ring. The group `G` acts by
conjugation on `R[N]`, hence permutes the block idempotents of `R[N]`. The sum of the block
idempotents in the `G`-orbit of `b` is a central idempotent of `R[G]`
(`TauCeti.blockOrbitSum`), and a block `B` of `R[G]` **covers** `b` if it lies below this sum
(`TauCeti.BlockCovers`).

For a finite group `G`:

* `B` covers `b` exactly when `B b ≠ 0`;
* the blocks of `R[N]` covered by `B` form exactly one orbit under conjugation by `G`, and every
  block of `R[N]` is covered by some block of `R[G]`, when `R` is a domain;
* for an irreducible representation `V` in `B` over a field, `B` covers `b` exactly when some
  irreducible constituent of the restriction of `V` to `N` lies in `b`, and exactly when every
  irreducible constituent lies in a `G`-conjugate of `b`. This applies both to the irreducible
  representations in characteristic zero and to those in characteristic `p`, since `R` only maps to
  the field.

## Main definitions

* `TauCeti.conjCenter N R g`: conjugation by `g : G` on the centre of `R[N]`.
* `TauCeti.blockOrbitSum b`: the sum of the `G`-orbit of `b`, as an element of the centre of `R[G]`.
* `TauCeti.BlockCovers B b`: the block `B` of `R[G]` covers the block `b` of `R[N]`.

## Main results

* `TauCeti.IsBlockIdempotent.isIdempotentElem_blockOrbitSum`: the orbit sum of a block is an
  idempotent.
* `TauCeti.blockOrbitSum_eq_sum_blockCovers`: it is the sum of the blocks that cover `b`.
* `TauCeti.IsBlockIdempotent.blockCovers_iff_mul_ne_zero`: `B` covers `b` if and only if `B b ≠ 0`.
* `TauCeti.BlockCovers.exists_conjCenter_eq`, `TauCeti.IsBlockIdempotent.exists_blockCovers`,
  `TauCeti.IsBlockIdempotent.exists_covering`: `B` covers the blocks of exactly one orbit, and every
  block is covered.
* `TauCeti.blockCovers_iff_exists_isAtom`, `TauCeti.blockCovers_iff_forall_isAtom`: covering, read
  from the constituents of the restriction to `N`.
* `TauCeti.blockCovers_principalBlockIdempotent_iff`,
  `TauCeti.blockCovers_principalBlockIdempotent_iff_mul_average`: the blocks covering the principal
  block of `k[N]` are those below its idempotent, which is `|N|⁻¹ ∑_{n ∈ N} n` if `|N|` is nonzero
  in `k`.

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

variable (N R) in
/-- **Conjugation by `g : G` on the centre of the group algebra of a normal subgroup.** -/
noncomputable def conjCenter (g : G) :
    Subalgebra.center R R[N] ≃ₐ[R] Subalgebra.center R R[N] :=
  Subalgebra.centerCongr (conjNormalAlgAut R R N g)

@[simp]
theorem coe_conjCenter (g : G) (b : Subalgebra.center R R[N]) :
    (conjCenter N R g b : R[N]) = conjNormalAlgAut R R N g b := (rfl)

@[simp]
theorem conjCenter_one (b : Subalgebra.center R R[N]) : conjCenter N R 1 b = b :=
  Subtype.ext <| by rw [coe_conjCenter, map_one, AlgEquiv.one_apply]

theorem conjCenter_conjCenter (g h : G) (b : Subalgebra.center R R[N]) :
    conjCenter N R g (conjCenter N R h b) = conjCenter N R (g * h) b :=
  Subtype.ext <| by simp only [coe_conjCenter, map_mul, AlgEquiv.mul_apply]

/-- In `R[G]`, conjugation by `g` on `R[N]` is conjugation by the group element `g`. -/
theorem of_mul_mapDomain_subtype (g : G) (x : R[N]) :
    of R G g * mapDomain N.subtype x =
      mapDomain N.subtype (conjNormalAlgAut R R N g x) * of R G g := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, mapDomain_add, mapDomain_add, mul_add, add_mul, hx, hy]
  | single n r => simp [single_mul_single]

/-- Conjugation by an element of `N` fixes the centre of `R[N]`. -/
theorem conjCenter_of_mem {g : G} (hg : g ∈ N) (b : Subalgebra.center R R[N]) :
    conjCenter N R g b = b := by
  have hof : of R G g = mapDomain N.subtype (of R N ⟨g, hg⟩) := by simp
  refine Subtype.ext (mapDomain_injective N.subtype_injective ?_)
  refine ((Group.isUnit g).map (of R G)).mul_right_cancel ?_
  rw [coe_conjCenter, ← of_mul_mapDomain_subtype, hof, ← mapDomain_mul,
    ← mapDomain_mul, Subalgebra.mem_center_iff.1 b.property]

/-- **Conjugation permutes the blocks of a normal subgroup.** -/
theorem IsBlockIdempotent.conjCenter {b : Subalgebra.center R R[N]} (hb : IsBlockIdempotent b)
    (g : G) : IsBlockIdempotent (conjCenter N R g b) := by
  have h := hb.domCongr (MulAut.conjNormal g : N ≃* N)
  rwa [← conjNormalAlgAut_apply] at h

/-- **The sum of the conjugates of a block**, in the centre of `R[G]`. For a block idempotent `b` of
`R[N]`, this is the sum of the distinct `G`-conjugates of `b`; it is `0` if there are infinitely
many. -/
noncomputable def blockOrbitSum (b : Subalgebra.center R R[N]) : Subalgebra.center R R[G] :=
  ⟨mapDomain N.subtype (∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c :
    Subalgebra.center R R[N]), by
    have hconj (g : G) : conjCenter N R g (∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c) =
        ∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c := by
      rw [AddEquivClass.map_finsum]
      simp_rw [AddEquivClass.map_finsum]
      refine finsum_mem_eq_of_bijOn (conjCenter N R g) ⟨?_, (conjCenter N R g).injective.injOn, ?_⟩
        fun _ _ ↦ rfl
      · rintro - ⟨h, rfl⟩
        exact ⟨g * h, (conjCenter_conjCenter g h b).symm⟩
      · rintro - ⟨h, rfl⟩
        exact ⟨_, ⟨g⁻¹ * h, rfl⟩, by
          rw [conjCenter_conjCenter, mul_inv_cancel_left]⟩
    rw [← conjInvariants_top, mem_conjInvariants_iff_commute]
    intro g _
    rw [of_mul_mapDomain_subtype, ← coe_conjCenter, hconj]⟩

theorem coe_blockOrbitSum (b : Subalgebra.center R R[N]) :
    (blockOrbitSum b : R[G]) = mapDomain N.subtype
      (∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c : Subalgebra.center R R[N]) := (rfl)

/-- The orbit sum depends only on the orbit. -/
@[simp]
theorem blockOrbitSum_conjCenter (g : G) (b : Subalgebra.center R R[N]) :
    blockOrbitSum (conjCenter N R g b) = blockOrbitSum b := by
  have : (Set.range fun h ↦ conjCenter N R h (conjCenter N R g b)) =
      Set.range fun h ↦ conjCenter N R h b := by
    simp_rw [conjCenter_conjCenter]
    exact (Equiv.mulRight g).surjective.range_comp fun h ↦ conjCenter N R h b
  exact Subtype.ext <| by rw [coe_blockOrbitSum, coe_blockOrbitSum, this]

/-- The orbit sum of an element fixed by conjugation is that element. -/
theorem coe_blockOrbitSum_of_forall_conjCenter_eq {b : Subalgebra.center R R[N]}
    (h : ∀ g : G, conjCenter N R g b = b) :
    (blockOrbitSum b : R[G]) = mapDomain N.subtype (b : R[N]) := by
  simp only [coe_blockOrbitSum, h, Set.range_const, finsum_mem_singleton]

/-- The orbit sum of `1` is `1`. -/
@[simp]
theorem blockOrbitSum_one : blockOrbitSum (1 : Subalgebra.center R R[N]) = 1 := Subtype.ext <| by
  rw [coe_blockOrbitSum_of_forall_conjCenter_eq fun g ↦ map_one _]
  exact map_one (mapDomainRingHom R N.subtype)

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
    (g : G) : BlockCovers B (conjCenter N R g b) ↔ BlockCovers B b := by
  rw [blockCovers_iff, blockCovers_iff, blockOrbitSum_conjCenter]

end Conj

section Finite

variable {R : Type*} [CommRing R] [Finite G] {B : Subalgebra.center R R[G]}
  {b b' : Subalgebra.center R R[N]}

private theorem finite_orbit (b : Subalgebra.center R R[N]) :
    (Set.range fun g ↦ conjCenter N R g b).Finite := Set.finite_range _

/-- The orbit sum of a block acts as the identity on each block of the orbit. -/
private theorem finsum_orbit_mul_self (hb : IsBlockIdempotent b) :
    (∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c) * b = b := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_orbit b), Finset.sum_mul,
    Finset.sum_eq_single b]
  · exact hb.isIdempotentElem.eq
  · intro c hc hne
    obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
    exact (hb.conjCenter g).mul_eq_zero_of_ne hb (Commute.all _ _) hne
  · exact fun h ↦ (h ((Set.Finite.mem_toFinset _).2 ⟨1, conjCenter_one b⟩)).elim

/-- The orbit sum of a block annihilates the blocks outside the orbit. -/
private theorem finsum_orbit_mul_eq_zero (hb : IsBlockIdempotent b) (hb' : IsBlockIdempotent b')
    (h : ∀ g : G, conjCenter N R g b ≠ b') :
    (∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c) * b' = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_orbit b), Finset.sum_mul]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
  exact (hb.conjCenter g).mul_eq_zero_of_ne hb' (Commute.all _ _) (h g)

/-- In `R[G]`, a block `b` of `R[N]` lies below its orbit sum. -/
theorem IsBlockIdempotent.blockOrbitSum_mul (hb : IsBlockIdempotent b) :
    (blockOrbitSum b : R[G]) * mapDomain N.subtype (b : R[N]) =
      mapDomain N.subtype (b : R[N]) := by
  rw [coe_blockOrbitSum, ← mapDomain_mul, ← Subalgebra.coe_mul, finsum_orbit_mul_self hb]

/-- **The orbit sum of a block is an idempotent.** -/
theorem IsBlockIdempotent.isIdempotentElem_blockOrbitSum (hb : IsBlockIdempotent b) :
    IsIdempotentElem (blockOrbitSum b) := by
  refine Subtype.ext ?_
  rw [Subalgebra.coe_mul]
  nth_rw 2 [coe_blockOrbitSum]
  rw [coe_blockOrbitSum, ← mapDomain_mul, ← Subalgebra.coe_mul]
  congr 2
  rw [mul_finsum_mem' _ _ (finite_orbit b)]
  refine finsum_mem_congr rfl ?_
  rintro - ⟨g, rfl⟩
  have := finsum_orbit_mul_self (hb.conjCenter g)
  simp_rw [conjCenter_conjCenter] at this
  rwa [show (Set.range fun h ↦ TauCeti.conjCenter N R (h * g) b) =
    Set.range fun h ↦ TauCeti.conjCenter N R h b from
      (Equiv.mulRight g).surjective.range_comp fun h ↦ TauCeti.conjCenter N R h b] at this

/-- **The orbit sum is the sum of the blocks that cover `b`**, for a complete family `B i` of
orthogonal block idempotents of `R[G]`. -/
theorem blockOrbitSum_eq_sum_blockCovers (hb : IsBlockIdempotent b) {ι : Type*} [Fintype ι]
    {B : ι → Subalgebra.center R R[G]} (hB : CompleteOrthogonalIdempotents B)
    (hBp : ∀ i, IsBlockIdempotent (B i)) [DecidablePred fun i ↦ BlockCovers (B i) b] :
    blockOrbitSum b = ∑ i with BlockCovers (B i) b, B i := by
  rw [← one_mul (blockOrbitSum b), ← hB.complete, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact h
  · exact ((hBp i).mul_eq_zero_or_eq_of_commute hb.isIdempotentElem_blockOrbitSum
      (Commute.all _ _)).resolve_right h

/-- **A block `B` covers `b` if and only if `B b ≠ 0`** in `R[G]`. -/
theorem IsBlockIdempotent.blockCovers_iff_mul_ne_zero (hB : IsBlockIdempotent B)
    (hb : IsBlockIdempotent b) :
    BlockCovers B b ↔ (B : R[G]) * mapDomain N.subtype (b : R[N]) ≠ 0 := by
  constructor
  · intro h h0
    -- Conjugating `B b = 0` gives `B c = 0` for every conjugate `c` of `b`.
    have hconj (g : G) :
        (B : R[G]) * mapDomain N.subtype (TauCeti.conjCenter N R g b : R[N]) = 0 := by
      have hu : IsUnit (of R G g) := (Group.isUnit g).map (of R G)
      refine hu.mul_left_eq_zero.1 ?_
      rw [mul_assoc, coe_conjCenter, ← of_mul_mapDomain_subtype, ← mul_assoc,
        ← Subalgebra.mem_center_iff.1 B.property, mul_assoc, h0, mul_zero]
    refine hB.ne_zero (h.symm.trans (Subtype.ext ?_))
    rw [Subalgebra.coe_mul, coe_blockOrbitSum,
      finsum_mem_eq_finite_toFinset_sum _ (finite_orbit b), AddSubmonoidClass.coe_finsetSum,
      ← mapDomainRingHom_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
    exact hconj g
  · intro h
    refine (hB.mul_eq_zero_or_eq_of_commute hb.isIdempotentElem_blockOrbitSum
      (Commute.all _ _)).resolve_left fun h0 ↦ h ?_
    rw [← hb.blockOrbitSum_mul, ← mul_assoc, ← Subalgebra.coe_mul, h0, ZeroMemClass.coe_zero,
      zero_mul]

/-- **A block covers only one orbit**: two blocks of `R[N]` covered by the same block of `R[G]` are
conjugate. -/
theorem BlockCovers.exists_conjCenter_eq (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hb' : IsBlockIdempotent b') (h : BlockCovers B b) (h' : BlockCovers B b') :
    ∃ g : G, conjCenter N R g b = b' := by
  by_contra! hne
  refine (hB.blockCovers_iff_mul_ne_zero hb').1 h' ?_
  rw [← blockCovers_iff.1 h, Subalgebra.coe_mul, mul_assoc, coe_blockOrbitSum,
    ← mapDomain_mul, ← Subalgebra.coe_mul, finsum_orbit_mul_eq_zero hb hb' hne]
  simp

end Finite

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] [Finite G]

/-- **Every block of `R[G]` covers a block of `R[N]`.** -/
theorem IsBlockIdempotent.exists_blockCovers (N : Subgroup G) [N.Normal]
    {B : Subalgebra.center R R[G]} (hB : IsBlockIdempotent B) :
    ∃ b : Subalgebra.center R R[N], IsBlockIdempotent b ∧ BlockCovers B b := by
  obtain ⟨n, b, hb, hbp⟩ :=
    exists_completeOrthogonalIdempotents_isBlockIdempotent_of_isDomain R N
  by_contra! h
  refine hB.ne_zero (Subtype.ext ?_)
  -- `B` is the sum of the products `B * b i`, which are all `0`.
  have hsum : ∑ i, mapDomainRingHom R N.subtype (b i : R[N]) = 1 := by
    rw [← map_sum, ← AddSubmonoidClass.coe_finsetSum, hb.complete, OneMemClass.coe_one, map_one]
  rw [← mul_one (B : R[G]), ← hsum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [mapDomainRingHom_apply]
  exact not_not.1 fun h0 ↦ h (b i) (hbp i) ((hB.blockCovers_iff_mul_ne_zero (hbp i)).2 h0)

/-- **Every block of `R[N]` is covered by a block of `R[G]`.** -/
theorem IsBlockIdempotent.exists_covering {b : Subalgebra.center R R[N]}
    (hb : IsBlockIdempotent b) :
    ∃ B : Subalgebra.center R R[G], IsBlockIdempotent B ∧ BlockCovers B b := by
  obtain ⟨n, B, hB, hBp⟩ :=
    exists_completeOrthogonalIdempotents_isBlockIdempotent_of_isDomain R G
  by_contra! h
  -- `b` is the sum of the products `B i * b`, which are all `0`.
  have h0 : mapDomain N.subtype (b : R[N]) = 0 := by
    rw [← one_mul (mapDomain N.subtype (b : R[N])),
      ← OneMemClass.coe_one (Subalgebra.center R R[G]), ← hB.complete,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ ↦
      not_not.1 fun h0 ↦ h (B i) (hBp i) (((hBp i).blockCovers_iff_mul_ne_zero hb).2 h0)
  exact hb.ne_zero <| Subtype.ext <|
    mapDomain_injective N.subtype_injective (h0.trans (mapDomain_zero _).symm)

end Domain

section Representation

variable {R k V : Type*} [CommRing R] [Finite G] [Field k] [Algebra R k] [AddCommGroup V]
  [Module k V] {B : Subalgebra.center R R[G]} {b : Subalgebra.center R R[N]}
  {ρ : Representation k G V}

omit [N.Normal] [Finite G] in
/-- An element of `R[N]` acts on a subrepresentation of the restriction of `ρ` to `N` as its image
in `R[G]` acts on `ρ`. -/
private theorem coe_asAlgebraHom_atom (σ : Subrepresentation (ρ.comp N.subtype)) (x : R[N])
    (v : σ.toSubmodule) :
    (σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) x) v : V) =
      ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (mapDomain N.subtype x)) v := by
  rw [Subrepresentation.coe_toRepresentation_asAlgebraHom_apply, mapRingHom_mapDomain,
    Representation.asAlgebraHom_mapDomain]

/-- If `B` covers `b` and contains `ρ`, every irreducible constituent of the restriction of `ρ` to
`N` lies in a conjugate of `b`. -/
private theorem exists_conjCenter_of_isAtom (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) (h : BlockCovers B b)
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ) :
    ∃ g : G, σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter N R g b : R[N])) = 1 := by
  have hirr := Representation.isIrreducible_toRepresentation_of_isAtom hσ
  -- The orbit sum acts as `1` on `ρ`, hence on `σ`.
  have horb : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (blockOrbitSum b : R[G])) = 1 := by
    have := congrArg (fun x : Subalgebra.center R R[G] ↦
      ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (x : R[G]))) h
    simpa only [Subalgebra.coe_mul, map_mul, hρ, one_mul] using this
  have hone : σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k)
      ((∑ᶠ c ∈ Set.range fun g ↦ conjCenter N R g b, c : Subalgebra.center R R[N]) : R[N])) =
        1 := by
    ext v
    rw [coe_asAlgebraHom_atom, ← coe_blockOrbitSum, horb, one_apply_eq_self,
      one_apply_eq_self]
  -- Each conjugate acts on `σ` as `0` or as `1`, and not all of them act as `0`.
  by_contra! hne
  have hzero (g : G) : σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter N R g b : R[N])) = 0 :=
    (hirr.asAlgebraHom_eq_zero_or_eq_one
      (mapRingHom_mem_center N (algebraMap R k) (conjCenter N R g b).property)
      (((hb.conjCenter g).isIdempotentElem.map (Subalgebra.center R R[N]).val).map
        (mapRingHom N (algebraMap R k)))).resolve_right (hne g)
  have : Nontrivial σ.toSubmodule := hirr.nontrivial
  refine one_ne_zero (α := Module.End k σ.toSubmodule) (hone.symm.trans ?_)
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_orbit b), AddSubmonoidClass.coe_finsetSum,
    map_sum, map_sum]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
  exact hzero g

omit [Finite G] in
/-- If a constituent `σ` of the restriction of `ρ` to `N` lies in the conjugate of `b` by `g`, then
its translate by `g⁻¹` lies in `b`. -/
private theorem asAlgebraHom_conjSubrep_inv {g : G} {σ : Subrepresentation (ρ.comp N.subtype)}
    (h : σ.toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (conjCenter N R g b : R[N])) = 1) :
    (Representation.conjSubrep ρ g⁻¹ σ).toRepresentation.asAlgebraHom
      (mapRingHom N (algebraMap R k) (b : R[N])) = 1 := by
  ext v
  have hv : ρ g v ∈ σ := by simpa using Representation.mem_conjSubrep_iff.1 v.property
  have hgv : ρ.asAlgebraHom (mapRingHom G (algebraMap R k)
      (mapDomain N.subtype (conjCenter N R g b : R[N]))) (ρ g v) = ρ g v := by
    rw [← coe_asAlgebraHom_atom σ _ ⟨_, hv⟩, h, one_apply_eq_self]
  have hcomm := congrArg (fun x ↦ ρ.asAlgebraHom (mapRingHom G (algebraMap R k) x) (v : V))
    (of_mul_mapDomain_subtype g (b : R[N]))
  simp only [map_mul, mul_apply_eq_comp, ← coe_conjCenter, of_apply, mapRingHom_single, map_one,
    Representation.asAlgebraHom_single, one_smul, hgv] at hcomm
  rw [coe_asAlgebraHom_atom, one_apply_eq_self]
  exact Function.LeftInverse.injective (ρ.inv_self_apply g) hcomm

/-- If a block `B` contains `ρ` and some subrepresentation of the restriction of `ρ` to `N` lies in
`b`, then `B` covers `b`. -/
private theorem blockCovers_of_isAtom (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1)
    {σ : Subrepresentation (ρ.comp N.subtype)} (hσ : IsAtom σ)
    (h : σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) (b : R[N])) = 1) :
    BlockCovers B b := by
  refine (hB.blockCovers_iff_mul_ne_zero hb).2 fun h0 ↦ ?_
  have : Nontrivial σ.toSubmodule :=
    (Representation.isIrreducible_toRepresentation_of_isAtom hσ).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.toSubmodule)
  refine hv (Subtype.ext ?_)
  have h1 := coe_asAlgebraHom_atom σ (b : R[N]) v
  have h2 := congrArg (fun x ↦ ρ.asAlgebraHom (mapRingHom G (algebraMap R k) x) (v : V)) h0
  simp only [map_mul, hρ, one_mul, map_zero, LinearMap.zero_apply] at h2
  rw [h, h2, one_apply_eq_self] at h1
  exact h1

variable [ρ.IsIrreducible]

/-- **Covering, read from one constituent.** Let `V` be an irreducible representation of `G` over a
field `k` over `R` that belongs to the block `B` of `R[G]`. Then `B` covers `b` if and only if some
irreducible constituent of the restriction of `V` to `N` belongs to `b`. -/
theorem blockCovers_iff_exists_isAtom (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) :
    BlockCovers B b ↔ ∃ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ ∧
      σ.toRepresentation.asAlgebraHom (mapRingHom N (algebraMap R k) (b : R[N])) = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hσ, h⟩ ↦ blockCovers_of_isAtom hB hb hρ hσ h⟩
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have : Nontrivial V := ‹ρ.IsIrreducible›.nontrivial
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (ρ.comp N.subtype)
  obtain ⟨g, hg⟩ := exists_conjCenter_of_isAtom hb hρ h hσ
  exact ⟨_, Representation.isAtom_conjSubrep_iff.2 hσ, asAlgebraHom_conjSubrep_inv hg⟩

/-- **Covering, read from all constituents.** Let `V` be an irreducible representation of `G` over a
field `k` over `R` that belongs to the block `B` of `R[G]`. Then `B` covers `b` if and only if every
irreducible constituent of the restriction of `V` to `N` belongs to a `G`-conjugate of `b`. -/
theorem blockCovers_iff_forall_isAtom (hB : IsBlockIdempotent B) (hb : IsBlockIdempotent b)
    (hρ : ρ.asAlgebraHom (mapRingHom G (algebraMap R k) (B : R[G])) = 1) :
    BlockCovers B b ↔ ∀ σ : Subrepresentation (ρ.comp N.subtype), IsAtom σ → ∃ g : G,
      σ.toRepresentation.asAlgebraHom
        (mapRingHom N (algebraMap R k) (conjCenter N R g b : R[N])) = 1 := by
  refine ⟨fun h σ hσ ↦ exists_conjCenter_of_isAtom hb hρ h hσ, fun h ↦ ?_⟩
  have : FiniteDimensional k V := ρ.asModuleEquiv.finiteDimensional
  have : Nontrivial V := ‹ρ.IsIrreducible›.nontrivial
  obtain ⟨σ, hσ⟩ := Representation.exists_isAtom (ρ.comp N.subtype)
  obtain ⟨g, hg⟩ := h σ hσ
  exact (blockCovers_conjCenter_iff g).1 (blockCovers_of_isAtom hB (hb.conjCenter g) hρ hσ hg)

end Representation

section Principal

variable {k : Type*} [Field k]

/-- Conjugation fixes the principal block of a normal subgroup. -/
@[simp]
theorem conjCenter_principalBlockIdempotent [Finite N] (g : G) :
    conjCenter N k g (principalBlockIdempotent k N) = principalBlockIdempotent k N := by
  have hb := isBlockIdempotent_principalBlockIdempotent k N
  refine (hb.conjCenter g).eq_principalBlockIdempotent_iff.2 ?_
  have haug := augmentation_mapDomainRingEquiv (R := k)
    (MulAut.conjNormal g : N ≃* N) (principalBlockIdempotent k N : k[N])
  rw [augmentation_principalBlockIdempotent] at haug
  rw [centerAugmentation_apply, coe_conjCenter, conjNormalAlgAut_apply]
  exact ne_of_eq_of_ne haug one_ne_zero

/-- **The blocks covering the principal block of `N`** are those below its idempotent. -/
theorem blockCovers_principalBlockIdempotent_iff [Finite N] {B : Subalgebra.center k k[G]} :
    BlockCovers B (principalBlockIdempotent k N) ↔
      (B : k[G]) * mapDomain N.subtype (principalBlockIdempotent k N : k[N]) = B := by
  rw [blockCovers_iff, Subtype.ext_iff, Subalgebra.coe_mul,
    coe_blockOrbitSum_of_forall_conjCenter_eq conjCenter_principalBlockIdempotent]

omit [N.Normal] in
/-- For a finite subgroup `N` of order nonzero in `k`, the image in `k[G]` of the principal block
idempotent of `k[N]` is `e_N = |N|⁻¹ ∑_{n ∈ N} n`. -/
theorem mapDomain_subtype_principalBlockIdempotent [Fintype N] (hk : (Nat.card N : k) ≠ 0) :
    mapDomain N.subtype (principalBlockIdempotent k N : k[N]) =
      groupAlgebraSubgroupAverage k N := by
  let : Invertible (Fintype.card N : k) :=
    invertibleOfNonzero (by rwa [← Nat.card_eq_fintype_card])
  rw [coe_principalBlockIdempotent_eq_average, GroupAlgebra.average, mapDomain_smul,
    ← mapDomainRingHom_apply, map_sum,
    groupAlgebraSubgroupAverage_eq_ringInverse_natCard_smul_subgroupCharSum, subgroupCharSum_def,
    Ring.inverse_eq_inv', invOf_eq_inv, Nat.card_eq_fintype_card]
  simp

/-- **The blocks covering the principal block of a normal `p'`-subgroup `N`** are the blocks of
`k[G]` below `e_N = |N|⁻¹ ∑_{n ∈ N} n`. -/
theorem blockCovers_principalBlockIdempotent_iff_mul_average [Fintype N]
    (hk : (Nat.card N : k) ≠ 0) {B : Subalgebra.center k k[G]} :
    BlockCovers B (principalBlockIdempotent k N) ↔
      (B : k[G]) * groupAlgebraSubgroupAverage k N = B := by
  rw [blockCovers_principalBlockIdempotent_iff, mapDomain_subtype_principalBlockIdempotent hk]

end Principal

end TauCeti
