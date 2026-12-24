/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.DirectSum.Ring
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.RingCoefficients
import TauCeti.Algebra.Ring.Action.Invariant
import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear

/-!
# The Tate cohomology ring `Ĥ*(G, R)`

Let `G` be a finite group, `k` a commutative ring and `R` a `k`-algebra on which `G` acts trivially.
The products `Ĥᵖ(G, R) × Ĥ^q(G, R) → Ĥ^(p+q)(G, R)` of
`TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.RingCoefficients` are unital and
associative, so they make the direct sum of the Tate groups over all integer degrees a ring,

`Ĥ*(G, R) = ⨁ r : ℤ, Ĥʳ(G, R)` (`TauCeti.TateCohomology.TateRing`).

It is graded commutative when `R` is commutative, but in general it is not a commutative ring. The
products are `k`-bilinear, so `Ĥ*(G, R)` is a graded `k`-algebra, in which the scalar `c` is the
class `c • 1` of degree zero.

An isomorphism `G ≃* H` of finite groups, paired with the identity of `R`, induces a
homomorphism of `k`-algebras `Ĥ*(G, R) → Ĥ*(H, R)`, functorially. In particular the group
`MulAut G` acts on `Ĥ*(G, R)` by `k`-algebra automorphisms that preserve the degree. A class is
fixed by this action exactly when each of its homogeneous components is
(`TauCeti.TateCohomology.mem_fixedPoints_tateRing_iff`).
If `G` is a subgroup of a larger group, the normalizer of `G` acts on `Ĥ*(G, R)` through its action
on `G` by conjugation.

## Main definitions

* `TauCeti.TateCohomology.trivialGRing`: the graded ring structure on `r ↦ Ĥʳ(G, R)`.
* `TauCeti.TateCohomology.trivialGAlgebra`: its graded `k`-algebra structure.
* `TauCeti.TateCohomology.TateRing`: the Tate cohomology ring `⨁ r, Ĥʳ(G, R)`.
* `TauCeti.TateCohomology.mapTateRing`: the algebra homomorphism induced by an isomorphism of
  groups.

## Main results

* `TauCeti.TateCohomology.TateRing.of_cupMul`: the product of homogeneous classes is `cupMul`.
* `TauCeti.TateCohomology.TateRing.of_mul_comm`: graded commutativity.
* `TauCeti.TateCohomology.TateRing.nsmul_eq_zero`: a natural number that is zero in `R` kills
  `Ĥ*(G, R)`.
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
      (cupMul R p q (p + q) rfl x y) = GradedMonoid.mk r (cupMul R p q r h x y) := by
  subst h
  rfl

variable (k G R) in
/-- **The Tate groups `Ĥʳ(G, R)`, `r : ℤ`, of a `k`-algebra `R` with trivial action form a graded
ring**, with product `TauCeti.TateCohomology.cupMul` and unit the class of `1` in degree zero. -/
instance trivialGRing : DirectSum.GRing fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r :=
  -- The bundled product below evaluates to `cupMul`, and `⟨r, x⟩` is `GradedMonoid.mk r x`, by
  -- definition, so the laws are those of `cupMul`, moved between degrees by `mk_cupMul`.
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
abbrev TateRing.of (r : ℤ) : tateCohomology (Rep.trivial k G R) r →+ TateRing k G R :=
  DirectSum.of (fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) r

/-- The class of `1` in degree zero is the unit of the Tate cohomology ring. -/
@[simp]
theorem TateRing.of_trivialOne : TateRing.of (k := k) (G := G) 0 (trivialOne R) = 1 :=
  (rfl)

/-- The unit of the graded ring `TauCeti.TateCohomology.trivialGRing` is the class of `1`. -/
@[simp]
theorem trivialGRing_one :
    GradedMonoid.GOne.one (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) =
      trivialOne R :=
  (rfl)

/-- The product of the graded ring `TauCeti.TateCohomology.trivialGRing` is `cupMul`. -/
@[simp]
theorem trivialGRing_mul {p q : ℤ} (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.GMul.mul (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) x y =
      cupMul R p q (p + q) rfl x y :=
  (rfl)

/-- **The product of homogeneous classes in the Tate cohomology ring is `cupMul`**, in any degree
`r` equal to the sum of the degrees. -/
theorem TateRing.of_cupMul {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    TateRing.of r (cupMul R p q r h x y) = TateRing.of p x * TateRing.of q y := by
  subst h
  rw [DirectSum.of_mul_of, trivialGRing_mul]

/-- **Graded commutativity of the Tate cohomology ring** of a commutative algebra:
`x y = (-1)^(p q) y x` for `x` of degree `p` and `y` of degree `q`. -/
theorem TateRing.of_mul_comm {R : Type u} [CommRing R] [Algebra k R] {p q : ℤ}
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    TateRing.of p x * TateRing.of q y =
      (p * q).negOnePow • (TateRing.of q y * TateRing.of p x) := by
  rw [← TateRing.of_cupMul rfl, ← TateRing.of_cupMul (add_comm q p), cupMul_comm, Units.smul_def,
    Units.smul_def, map_zsmul]

/-! ### The algebra structure -/

/-- Left multiplication by the class of a scalar `c` is multiplication by `c`. -/
private theorem mk_smul_trivialOne_mul (c : k) {q : ℤ} (x : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.mk (A := fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r) 0 (c • trivialOne R) *
      GradedMonoid.mk q x = GradedMonoid.mk q (c • x) := by
  rw [GradedMonoid.mk_mul_mk, trivialGRing_mul, mk_cupMul (zero_add q), map_smul,
    LinearMap.smul_apply, trivialOne_cupMul]

/-- Right multiplication by the class of a scalar `c` is multiplication by `c`. -/
private theorem mk_mul_smul_trivialOne (c : k) {q : ℤ} (x : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.mk q x * GradedMonoid.mk (A := fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r) 0
      (c • trivialOne R) = GradedMonoid.mk q (c • x) := by
  rw [GradedMonoid.mk_mul_mk, trivialGRing_mul, mk_cupMul (add_zero q), map_smul,
    cupMul_trivialOne]

variable (k G R) in
/-- **The Tate cohomology ring is a graded `k`-algebra**: the scalar `c` is the class `c • 1` of
degree zero. -/
instance trivialGAlgebra :
    DirectSum.GAlgebra k fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r where
  toFun := (LinearMap.toSpanSingleton k _ (trivialOne R)).toAddMonoidHom
  map_one := by
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply, one_smul, trivialGRing_one]
  map_mul c d := by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    rw [← GradedMonoid.mk_mul_mk, mk_smul_trivialOne_mul, mul_smul]
  commutes c := fun ⟨q, x⟩ ↦ by
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    exact (mk_smul_trivialOne_mul c x).trans (mk_mul_smul_trivialOne c x).symm
  smul_def c := fun ⟨q, x⟩ ↦ by
    rw [LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
    exact (mk_smul_trivialOne_mul c x).symm

/-- The scalar `c` of the graded algebra `TauCeti.TateCohomology.trivialGAlgebra` is `c • 1`. -/
@[simp]
theorem trivialGAlgebra_toFun (c : k) :
    DirectSum.GAlgebra.toFun (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) c =
      c • trivialOne R :=
  (rfl)

/-- The scalar `c` in the Tate cohomology ring is the class `c • 1` of degree zero. -/
theorem TateRing.algebraMap_apply (c : k) :
    algebraMap k (TateRing k G R) c = TateRing.of 0 (c • trivialOne R) := by
  rw [DirectSum.algebraMap_apply, trivialGAlgebra_toFun]

/-- A natural number that is zero in the coefficients `R` kills the Tate cohomology ring. In
particular `p` kills `Ĥ*(G, 𝔽_p)`. -/
theorem TateRing.nsmul_eq_zero {n : ℕ} (hn : (n : R) = 0) (x : TateRing k G R) : n • x = 0 := by
  refine DFinsupp.ext fun r ↦ ?_
  rw [DFinsupp.smul_apply, DFinsupp.zero_apply, ← Nat.cast_smul_eq_nsmul k]
  exact smul_eq_zero_of_forall_smul_eq_zero (fun a : R ↦ by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hn, zero_mul]) (x r)

/-! ### Functoriality along isomorphisms of groups -/

section Map

variable {H K : Type u} [Group H] [Fintype H] [Group K] [Fintype K]

variable (k R) in
/-- **The algebra homomorphism `Ĥ*(G, R) → Ĥ*(H, R)` induced by an isomorphism `e : G ≃* H` of
finite groups**, paired with the identity of `R`. -/
def mapTateRing (e : G ≃* H) : TateRing k G R →ₐ[k] TateRing k H R where
  __ := DirectSum.map fun r ↦ (TateCohomology.map e
    (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r).hom.toAddMonoidHom
  -- In each law the underlying function is `DirectSum.map` of the maps of Tate groups by definition.
  map_one' := by
    rw [DirectSum.one_def, DirectSum.one_def, trivialGRing_one, trivialGRing_one]
    exact (DirectSum.map_of _ _ _).trans (congrArg _ (map_trivialOne e))
  map_mul' := TauCeti.DirectSum.map_mul_of_forall_gMul _ fun x y ↦ by
    rw [trivialGRing_mul, trivialGRing_mul]
    exact map_cupMul e rfl x y
  commutes' c := by
    rw [TateRing.algebraMap_apply, TateRing.algebraMap_apply]
    refine (DirectSum.map_of _ _ _).trans (congrArg _ ?_)
    exact (map_smul (TateCohomology.map e _ 0).hom c _).trans (congrArg _ (map_trivialOne e))

/-- On homogeneous classes `mapTateRing` is the map of Tate groups. -/
@[simp]
theorem mapTateRing_of (e : G ≃* H) (r : ℤ) (x : tateCohomology (Rep.trivial k G R) r) :
    mapTateRing k R e (TateRing.of r x) =
      TateRing.of r (TateCohomology.map e
        (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r x) :=
  -- `mapTateRing` is by definition `DirectSum.map` of these maps.
  DirectSum.map_of _ _ _

/-- `mapTateRing` acts componentwise. -/
@[simp]
theorem mapTateRing_apply (e : G ≃* H) (x : TateRing k G R) (r : ℤ) :
    mapTateRing k R e x r = TateCohomology.map e
      (Rep.isIntertwiningMap_trivial (R := k) R (e : G →* H)).toRes r (x r) :=
  -- As for `mapTateRing_of`.
  DirectSum.map_apply _ _ _

/-- The identity of `G` induces the identity of the Tate cohomology ring. -/
@[simp]
theorem mapTateRing_refl : mapTateRing k R (MulEquiv.refl G) = AlgHom.id k _ := by
  refine AlgHom.ext fun x ↦ DFinsupp.ext fun r ↦ (mapTateRing_apply _ x r).trans ?_
  rw [TateCohomology.map_congr rfl (ψ := 𝟙 (Rep.trivial k G R)) (by simp) r,
    TateCohomology.map_id, ModuleCat.id_apply, AlgHom.id_apply]

/-- A composite of isomorphisms of groups induces the composite of the algebra homomorphisms. -/
theorem mapTateRing_trans (e : G ≃* H) (f : H ≃* K) :
    mapTateRing k R (e.trans f) = (mapTateRing k R f).comp (mapTateRing k R e) := by
  refine AlgHom.ext fun x ↦ DFinsupp.ext fun r ↦ (mapTateRing_apply _ x r).trans ?_
  rw [AlgHom.comp_apply, mapTateRing_apply, mapTateRing_apply, ← ModuleCat.comp_apply,
    ← TateCohomology.map_comp]
  exact ConcreteCategory.congr_hom (TateCohomology.map_congr rfl (by simp) r) (x r)

end Map

/-! ### The action of the automorphism group -/

/-- **The automorphism group of `G` acts on `Ĥ*(G, R)` by ring automorphisms**, each automorphism
being paired with the identity of `R`. They are `k`-linear
(`TauCeti.TateCohomology.mulAutSMulCommClass`). -/
instance mulAutMulSemiringAction : MulSemiringAction (MulAut G) (TateRing k G R) :=
  .compHom _
    ({ toFun α := (mapTateRing k R α : TateRing k G R →+* TateRing k G R)
       map_one' := by
         rw [MulAut.one_def, mapTateRing_refl, AlgHom.id_toRingHom, RingHom.one_def]
       map_mul' α β := by
         rw [MulAut.mul_def, mapTateRing_trans, AlgHom.comp_toRingHom, RingHom.mul_def] } :
      MulAut G →* (TateRing k G R →+* TateRing k G R))

/-- An automorphism of `G` acts on the Tate cohomology ring by `TauCeti.TateCohomology.mapTateRing`.
-/
@[simp]
theorem mulAut_smul_tateRing (α : MulAut G) (x : TateRing k G R) :
    α • x = mapTateRing k R α x :=
  (rfl)

/-- The automorphism group of `G` acts on the Tate cohomology ring by `k`-linear maps. -/
instance mulAutSMulCommClass : SMulCommClass (MulAut G) k (TateRing k G R) where
  smul_comm α c x := by rw [mulAut_smul_tateRing, mulAut_smul_tateRing, map_smul]

/-- **The invariants of the automorphism group, degree by degree**: an element of `Ĥ*(G, R)` is
fixed by `MulAut G` if and only if its components are. -/
theorem mem_fixedPoints_tateRing_iff (x : TateRing k G R) :
    x ∈ FixedPoints.subring (TateRing k G R) (MulAut G) ↔
      ∀ (r : ℤ) (α : G ≃* G), TateCohomology.map α
        (Rep.isIntertwiningMap_trivial (R := k) R (α : G →* G)).toRes r (x r) = x r := by
  rw [FixedPoints.mem_subring, forall_comm]
  refine forall_congr' fun α ↦ DFinsupp.ext_iff.trans (forall_congr' fun r ↦ ?_)
  rw [mulAut_smul_tateRing, mapTateRing_apply]

end TauCeti.TateCohomology
