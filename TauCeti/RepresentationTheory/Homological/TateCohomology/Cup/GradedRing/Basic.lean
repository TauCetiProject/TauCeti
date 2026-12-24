/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.DirectSum.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.GradedRing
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

* `TauCeti.TateCohomology.TateRing.of_mul_of`: the product of homogeneous classes is `cupMul`.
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

open CategoryTheory DirectSum MonoidalCategory

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {R : Type u} [Ring R] [Algebra k R]

/-! ### The graded ring -/

/-- The unit `1 ∈ Ĥ⁰(G, R)`, as the morphism `k ⟶ Ĥ⁰(G, R)` sending `c` to `c • 1`. -/
private abbrev trivialOneHom : 𝟙_ (ModuleCat.{u} k) ⟶ tateCohomology (Rep.trivial k G R) 0 :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (trivialOne R))

/-- `cupMul`, as a morphism out of the tensor product. -/
private abbrev cupMulHom (p q r : ℤ) (h : p + q = r) :
    tateCohomology (Rep.trivial k G R) p ⊗ tateCohomology (Rep.trivial k G R) q ⟶
      tateCohomology (Rep.trivial k G R) r :=
  ModuleCat.ofHom (TensorProduct.lift (cupMul R p q r h))

/-- The morphism `k ⟶ Ĥ⁰(G, R)` of the unit sends `c` to `c • 1`. -/
private theorem trivialOneHom_apply (c : k) :
    (trivialOneHom (G := G) (R := R)).hom c = c • trivialOne R :=
  rfl

/-- The morphism of `cupMul` sends `x ⊗ y` to `cupMul x y`. -/
private theorem cupMulHom_tmul {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    (cupMulHom p q r h).hom (x ⊗ₜ y) = cupMul R p q r h x y :=
  rfl

/-- Transporting a product along an identification of degrees gives the product in the new
degree. -/
private theorem eqToHom_cupMul {p q r s : ℤ} (h : p + q = r) (h' : p + q = s)
    (e : tateCohomology (Rep.trivial k G R) r = tateCohomology (Rep.trivial k G R) s)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    (eqToHom e).hom (cupMul R p q r h x y) = cupMul R p q s h' x y := by
  obtain rfl : r = s := h.symm.trans h'
  rw [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]

/-- The left unit law of `cupMul`, as morphisms. -/
private theorem trivialOneHom_whiskerRight_cupMulHom {q r : ℤ} (h : 0 + q = r)
    (e : tateCohomology (Rep.trivial k G R) q = tateCohomology (Rep.trivial k G R) r) :
    (trivialOneHom ▷ _) ≫ cupMulHom 0 q r h = (λ_ _).hom ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext fun c x ↦ by
    simp [trivialOneHom_apply, cupMulHom_tmul, ← eqToHom_cupMul (zero_add q) h e]

/-- The right unit law of `cupMul`, as morphisms. -/
private theorem whiskerLeft_trivialOneHom_cupMulHom {p r : ℤ} (h : p + 0 = r)
    (e : tateCohomology (Rep.trivial k G R) p = tateCohomology (Rep.trivial k G R) r) :
    (_ ◁ trivialOneHom) ≫ cupMulHom p 0 r h = (ρ_ _).hom ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext fun x c ↦ by
    simp [trivialOneHom_apply, cupMulHom_tmul, ← eqToHom_cupMul (add_zero p) h e]

/-- The associativity of `cupMul`, as morphisms. -/
private theorem cupMulHom_assoc {p q s r₁ r₂ r r' : ℤ} (h₁ : p + q = r₁) (h : r₁ + s = r)
    (h₂ : q + s = r₂) (h' : p + r₂ = r')
    (e : tateCohomology (Rep.trivial k G R) r' = tateCohomology (Rep.trivial k G R) r) :
    (cupMulHom p q r₁ h₁ ▷ _) ≫ cupMulHom r₁ s r h =
      (α_ _ _ _).hom ≫ (_ ◁ cupMulHom q s r₂ h₂) ≫ cupMulHom p r₂ r' h' ≫ eqToHom e :=
  ModuleCat.MonoidalCategory.tensor_ext₃' fun x y z ↦ by
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply]
    -- `simp` does not apply `whiskerLeft_apply` to the nested tensor `x ⊗ₜ (y ⊗ₜ z)`; `rw` does.
    rw [ModuleCat.MonoidalCategory.whiskerLeft_apply]
    simpa [cupMulHom_tmul, eqToHom_cupMul h' (by omega) e] using cupMul_assoc h₁ h₂ h x y z

variable (k G R) in
/-- **The Tate groups `Ĥʳ(G, R)`, `r : ℤ`, of a `k`-algebra `R` with trivial action form a graded
ring**, with product `TauCeti.TateCohomology.cupMul` and unit the class of `1` in degree zero. -/
instance trivialGRing : DirectSum.GRing fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r :=
  TauCeti.ModuleCat.gRingOfHomogeneous _
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (trivialOne R)))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (cupMul R p q (p + q) rfl)))
    -- The laws are tactic blocks so that they may use this file's private lemmas.
    (fun _ ↦ by exact trivialOneHom_whiskerRight_cupMulHom _ _)
    (fun _ ↦ by exact whiskerLeft_trivialOneHom_cupMulHom _ _)
    (fun _ _ _ ↦ by exact cupMulHom_assoc _ _ _ _ _)

variable (k G R) in
/-- **The Tate cohomology ring** `Ĥ*(G, R) = ⨁ r : ℤ, Ĥʳ(G, R)` of a finite group `G` with
coefficients in a `k`-algebra `R` on which `G` acts trivially. -/
abbrev TateRing : Type u := ⨁ r : ℤ, tateCohomology (Rep.trivial k G R) r

/-- The class `x ∈ Ĥʳ(G, R)`, as a homogeneous element of the Tate cohomology ring. -/
abbrev TateRing.of (r : ℤ) : tateCohomology (Rep.trivial k G R) r →+ TateRing k G R :=
  DirectSum.of (fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) r

/-- The unit of the graded ring `TauCeti.TateCohomology.trivialGRing` is the class of `1`. -/
@[simp]
theorem trivialGRing_one :
    GradedMonoid.GOne.one (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) =
      trivialOne R :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gOne _ trivialOneHom
    (fun p q ↦ cupMulHom p q (p + q) rfl) _ _ _).trans
    ((trivialOneHom_apply 1).trans (one_smul k _))

/-- The class of `1` in degree zero is the unit of the Tate cohomology ring. -/
@[simp]
theorem TateRing.of_trivialOne : TateRing.of (k := k) (G := G) 0 (trivialOne R) = 1 := by
  rw [DirectSum.one_def, trivialGRing_one]

/-- The product of the graded ring `TauCeti.TateCohomology.trivialGRing` is `cupMul`. -/
@[simp]
theorem trivialGRing_mul {p q : ℤ} (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    GradedMonoid.GMul.mul (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) x y =
      cupMul R p q (p + q) rfl x y :=
  (TauCeti.ModuleCat.gRingOfHomogeneous_gMul _ trivialOneHom
    (fun p q ↦ cupMulHom p q (p + q) rfl) _ _ _ x y).trans (cupMulHom_tmul rfl x y)

/-- **The product of homogeneous classes in the Tate cohomology ring is `cupMul`.** -/
@[simp]
theorem TateRing.of_mul_of {p q : ℤ} (x : tateCohomology (Rep.trivial k G R) p)
    (y : tateCohomology (Rep.trivial k G R) q) :
    TateRing.of p x * TateRing.of q y = TateRing.of (p + q) (cupMul R p q (p + q) rfl x y) := by
  rw [DirectSum.of_mul_of, trivialGRing_mul]

/-- The class `cupMul x y`, in any degree `r` equal to the sum of the degrees of `x` and `y`, is the
product of `x` and `y` in the Tate cohomology ring. -/
theorem TateRing.of_cupMul {p q r : ℤ} (h : p + q = r)
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    TateRing.of r (cupMul R p q r h x y) = TateRing.of p x * TateRing.of q y := by
  subst h
  rw [TateRing.of_mul_of]

/-- **Graded commutativity of the Tate cohomology ring** of a commutative algebra:
`x y = (-1)^(p q) y x` for `x` of degree `p` and `y` of degree `q`. -/
theorem TateRing.of_mul_comm {R : Type u} [CommRing R] [Algebra k R] {p q : ℤ}
    (x : tateCohomology (Rep.trivial k G R) p) (y : tateCohomology (Rep.trivial k G R) q) :
    TateRing.of p x * TateRing.of q y =
      (p * q).negOnePow • (TateRing.of q y * TateRing.of p x) := by
  rw [← TateRing.of_cupMul rfl, ← TateRing.of_cupMul (add_comm q p), cupMul_comm, Units.smul_def,
    Units.smul_def, map_zsmul]

/-! ### The algebra structure -/

variable (k G R) in
/-- **The Tate cohomology ring is a graded `k`-algebra**: the scalar `c` is the class `c • 1` of
degree zero. -/
instance trivialGAlgebra :
    DirectSum.GAlgebra k fun r : ℤ ↦ tateCohomology (Rep.trivial k G R) r :=
  TauCeti.ModuleCat.gAlgebraOfHomogeneous (fun r ↦ tateCohomology (Rep.trivial k G R) r)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (trivialOne R)))
    (fun p q ↦ ModuleCat.ofHom (TensorProduct.lift (cupMul R p q (p + q) rfl)))
    (fun _ ↦ by exact trivialOneHom_whiskerRight_cupMulHom _ _)
    (fun _ ↦ by exact whiskerLeft_trivialOneHom_cupMulHom _ _)
    (fun _ _ _ ↦ by exact cupMulHom_assoc _ _ _ _ _)

/-- The scalar `c` of the graded algebra `TauCeti.TateCohomology.trivialGAlgebra` is `c • 1`. -/
@[simp]
theorem trivialGAlgebra_toFun (c : k) :
    DirectSum.GAlgebra.toFun (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial k G R) r : Type u)) c =
      c • trivialOne R :=
  (TauCeti.ModuleCat.gAlgebraOfHomogeneous_toFun _ trivialOneHom
    (fun p q ↦ cupMulHom p q (p + q) rfl) _ _ _ c).trans (trivialOneHom_apply c)

/-- The scalar `c` in the Tate cohomology ring is the class `c • 1` of degree zero. -/
@[simp]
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
  rw [AlgHom.comp_apply, mapTateRing_apply, mapTateRing_apply, ← ModuleCat.comp_apply]
  exact ConcreteCategory.congr_hom (map_comp_map _ _ rfl _ (by simp) r).symm (x r)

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
