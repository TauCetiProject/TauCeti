/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.RingCoefficients

/-!
# The Tate cohomology ring `Ĥ*(G, R)`

Let `G` be a finite group, `k` a commutative ring and `R` a `k`-algebra on which `G` acts trivially.
The products `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)` of
`TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.RingCoefficients` are unital and
associative, so they make the direct sum of the Tate groups over all integer degrees a ring,

`Ĥ*(G, R) = ⨁ r : ℤ, Ĥʳ(G, R)` (`TauCeti.TateCohomology.TateRing`).

It is graded commutative when `R` is commutative, but in general it is not a commutative ring.

An isomorphism `G ≃* H` of finite groups, paired with the identity of `R`, induces a ring
homomorphism `Ĥ*(G, R) → Ĥ*(H, R)`, functorially. In particular the group `MulAut G` acts on
`Ĥ*(G, R)` by ring automorphisms that preserve the degree. A class is fixed by this action exactly
when each of its homogeneous components is (`TauCeti.TateCohomology.mem_fixedPoints_tateRing_iff`).
If `G` is a subgroup of a larger group, the normalizer of `G` acts on `Ĥ*(G, R)` through its action
on `G` by conjugation.

## Main definitions

* `TauCeti.TateCohomology.trivialGRing`: the graded ring structure on `r ↦ Ĥʳ(G, R)`.
* `TauCeti.TateCohomology.TateRing`: the Tate cohomology ring `⨁ r, Ĥʳ(G, R)`.
* `TauCeti.TateCohomology.mapTateRing`: the ring homomorphism induced by an isomorphism of groups.

## Main results

* `TauCeti.TateCohomology.ofTateRing_cupMul`: the product of homogeneous classes is `cupMul`.
* `TauCeti.TateCohomology.ofTateRing_mul_comm`: graded commutativity.
* `TauCeti.TateCohomology.mem_fixedPoints_tateRing_iff`: the invariants of `MulAut G`, degree by
  degree.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter VI, §5.
-/

public noncomputable section

universe u

open CategoryTheory DirectSum

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {R : Type u} [Ring R] [Algebra k R]

/-- A product of classes, as an element of the graded monoid, does not depend on how the sum of the
degrees is written. -/
private theorem mk_cupMul {p q r : ℤ} (h : p + q = r) (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.mk (A := fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r) (p + q)
      (cupMul R p q (p + q) rfl x y) = ⟨r, cupMul R p q r h x y⟩ := by
  subst h
  rfl

variable (k G R) in
/-- **The Tate groups `Ĥʳ(G, R)`, `r : ℤ`, of a `k`-algebra `R` with trivial action form a graded
ring**, with product `TauCeti.TateCohomology.cupMul` and unit the class of `1` in degree zero. -/
instance trivialGRing : DirectSum.GRing fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r :=
  TauCeti.DirectSum.gRingOfMul
    (fun p q ↦ LinearMap.toAddMonoidHom'.comp (cupMul R p q (p + q) rfl).toAddMonoidHom)
    (trivialOne R)
    (fun {r} x ↦ by
      exact (mk_cupMul (zero_add r) _ x).trans (congrArg _ (trivialOne_cupMul _ x)))
    (fun {r} x ↦ by
      exact (mk_cupMul (add_zero r) x _).trans (congrArg _ (cupMul_trivialOne _ x)))
    (fun {p q s} x y z ↦ by
      exact (mk_cupMul (add_assoc p q s) _ z).trans (congrArg _ (cupMul_assoc _ rfl _ x y z)))

variable (k G R) in
/-- **The Tate cohomology ring** `Ĥ*(G, R) = ⨁ r : ℤ, Ĥʳ(G, R)` of a finite group `G` with
coefficients in a `k`-algebra `R` on which `G` acts trivially. -/
abbrev TateRing : Type u := ⨁ r : ℤ, tateCohomology (Rep.trivial k G R) r

/-- The class `x ∈ Ĥʳ(G, R)`, as a homogeneous element of the Tate cohomology ring. -/
abbrev ofTateRing (r : ℤ) : tateCohomology (Rep.trivial k G R) r →+ TateRing k G R :=
  DirectSum.of (fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) r

/-- The class of `1` in degree zero is the unit of the Tate cohomology ring. -/
@[simp]
theorem ofTateRing_trivialOne : ofTateRing (k := k) (G := G) 0 (trivialOne R) = 1 :=
  (rfl)

/-- The unit of the graded ring `TauCeti.TateCohomology.trivialGRing` is the class of `1`. -/
theorem trivialGRing_one :
    GradedMonoid.GOne.one (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) =
      trivialOne R :=
  (rfl)

/-- The product of the graded ring `TauCeti.TateCohomology.trivialGRing` is `cupMul`. -/
theorem trivialGRing_mul {p q : ℤ} (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.GMul.mul (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) x y =
      cupMul R p q (p + q) rfl x y :=
  (rfl)

/-- **The product of homogeneous classes in the Tate cohomology ring is `cupMul`**, in any degree
`r` equal to the sum of the degrees. -/
theorem ofTateRing_cupMul {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    ofTateRing r (cupMul R p q r h x y) = ofTateRing p x * ofTateRing q y := by
  subst h
  rw [DirectSum.of_mul_of, trivialGRing_mul]

/-- **Graded commutativity of the Tate cohomology ring** of a commutative algebra:
`x y = (-1)^(p q) y x` for `x` of degree `p` and `y` of degree `q`. -/
theorem ofTateRing_mul_comm {R : Type u} [CommRing R] [Algebra k R] {p q : ℤ}
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    ofTateRing p x * ofTateRing q y =
      (p * q).negOnePow • (ofTateRing q y * ofTateRing p x) := by
  rw [← ofTateRing_cupMul rfl, ← ofTateRing_cupMul (add_comm q p), cupMul_comm, Units.smul_def,
    Units.smul_def, map_zsmul]

/-! ### Functoriality along isomorphisms of groups -/

section Map

variable {H K : Type u} [Group H] [Fintype H] [Group K] [Fintype K]

variable (k R) in
/-- The component of `TauCeti.TateCohomology.mapTateRing` on the classes of degree `r`. -/
private def mapTateRingComponent (e : G ≃* H) (r : ℤ) :
    tateCohomology (Rep.trivial k G R) r →+ TateRing k H R :=
  (ofTateRing r).comp (TateCohomology.map e
    (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r).hom.toAddMonoidHom

private theorem mapTateRingComponent_apply (e : G ≃* H) (r : ℤ)
    (x : tateCohomology (Rep.trivial k G R) r) :
    mapTateRingComponent k R e r x = ofTateRing r (TateCohomology.map e
      (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r x) :=
  (rfl)

private theorem mapTateRingComponent_one (e : G ≃* H) :
    mapTateRingComponent k R e 0 (GradedMonoid.GOne.one
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u))) = 1 := by
  rw [trivialGRing_one, mapTateRingComponent_apply, map_trivialOne, ofTateRing_trivialOne]

private theorem mapTateRingComponent_mul (e : G ≃* H) {p q : ℤ}
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    mapTateRingComponent k R e (p + q) (GradedMonoid.GMul.mul
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) x y) =
      mapTateRingComponent k R e p x * mapTateRingComponent k R e q y := by
  rw [trivialGRing_mul, mapTateRingComponent_apply, map_cupMul, ofTateRing_cupMul,
    mapTateRingComponent_apply, mapTateRingComponent_apply]

variable (k R) in
/-- **The ring homomorphism `Ĥ*(G, R) → Ĥ*(H, R)` induced by an isomorphism `e : G ≃* H` of finite
groups**, paired with the identity of `R`. -/
def mapTateRing (e : G ≃* H) : TateRing k G R →+* TateRing k H R :=
  DirectSum.toSemiring (mapTateRingComponent k R e) (mapTateRingComponent_one e)
    (mapTateRingComponent_mul e)

/-- On homogeneous classes `mapTateRing` is the map of Tate groups. -/
@[simp]
theorem mapTateRing_of (e : G ≃* H) (r : ℤ) (x : tateCohomology (Rep.trivial k G R) r) :
    mapTateRing k R e (ofTateRing r x) =
      ofTateRing r (TateCohomology.map e
        (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r x) := by
  rw [mapTateRing, DirectSum.toSemiring_of, mapTateRingComponent_apply]

/-- `mapTateRing` acts componentwise. -/
@[simp]
theorem mapTateRing_apply (e : G ≃* H) (x : TateRing k G R) (r : ℤ) :
    mapTateRing k R e x r = TateCohomology.map e
      (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r (x r) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply, map_add]
  | of s x =>
    rw [mapTateRing_of]
    by_cases h : s = r
    · subst h
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        map_zero]

/-- The identity of `G` induces the identity of the Tate cohomology ring. -/
@[simp]
theorem mapTateRing_refl : mapTateRing k R (MulEquiv.refl G) = RingHom.id _ := by
  refine RingHom.ext fun x ↦ DFinsupp.ext fun r ↦ (mapTateRing_apply _ x r).trans ?_
  rw [TateCohomology.map_congr rfl (ψ := 𝟙 (Rep.trivial k G R)) (by simp) r,
    TateCohomology.map_id, ModuleCat.id_apply, RingHom.id_apply]

/-- A composite of isomorphisms of groups induces the composite of the ring homomorphisms. -/
theorem mapTateRing_trans (e : G ≃* H) (f : H ≃* K) :
    mapTateRing k R (e.trans f) = (mapTateRing k R f).comp (mapTateRing k R e) := by
  refine RingHom.ext fun x ↦ DFinsupp.ext fun r ↦ (mapTateRing_apply _ x r).trans ?_
  rw [RingHom.comp_apply, mapTateRing_apply, mapTateRing_apply, ← ModuleCat.comp_apply,
    ← TateCohomology.map_comp]
  exact ConcreteCategory.congr_hom (TateCohomology.map_congr rfl (by simp) r) (x r)

end Map

/-! ### The action of the automorphism group -/

/-- **The automorphism group of `G` acts on `Ĥ*(G, R)` by ring automorphisms**, each automorphism
being paired with the identity of `R`. -/
instance mulAutMulSemiringAction : MulSemiringAction (MulAut G) (TateRing k G R) where
  smul α := mapTateRing k R α
  one_smul x := by exact RingHom.congr_fun mapTateRing_refl x
  mul_smul α β x := by exact RingHom.congr_fun (mapTateRing_trans β α) x
  smul_zero α := map_zero (mapTateRing k R α)
  smul_add α := map_add (mapTateRing k R α)
  smul_one α := map_one (mapTateRing k R α)
  smul_mul α := map_mul (mapTateRing k R α)

/-- An automorphism of `G` acts on the Tate cohomology ring by `TauCeti.TateCohomology.mapTateRing`.
-/
theorem mulAut_smul_tateRing (α : MulAut G) (x : TateRing k G R) :
    α • x = mapTateRing k R α x :=
  (rfl)

/-- **The invariants of the automorphism group, degree by degree**: an element of `Ĥ*(G, R)` is
fixed by `MulAut G` if and only if its components are. -/
theorem mem_fixedPoints_tateRing_iff (x : TateRing k G R) :
    x ∈ FixedPoints.subring (TateRing k G R) (MulAut G) ↔
      ∀ (r : ℤ) (α : G ≃* G), TateCohomology.map α
        (Rep.isIntertwiningMap_trivial (R := k) R (α : G →* G)).toRes r (x r) = x r := by
  rw [forall_comm]
  refine forall_congr' fun α ↦ DFinsupp.ext_iff.trans (forall_congr' fun r ↦ ?_)
  exact Eq.congr_left (mapTateRing_apply α x r)

end TauCeti.TateCohomology
