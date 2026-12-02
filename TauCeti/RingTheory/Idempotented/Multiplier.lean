/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.RingTheory.Idempotented.NondegMod

/-!
# Group actions on nondegenerate modules from left multipliers

Let `H` be an idempotented nonunital algebra over a commutative semiring `A`, and let a monoid `G`
act on `H` by `A`-linear *left multipliers*: `τ : Representation A G H` with
`τ g (x * y) = τ g x * y`. For the Hecke algebra `H(G, A)` of a locally profinite group, `τ` is
left translation `(λ_g f)(x) = f(g⁻¹ x)`.

On a nondegenerate module `M` over the unitization `A ⊕ H`, every `m` is fixed by an idempotent
`e` of `H`, and `g • m = τ g e • m` does not depend on the choice of `e`. This defines a
representation `TauCeti.multiplierRep τ hτ hM` of `G` on `M`
(`TauCeti.multiplierRep_apply_of_smul_eq`), with `g • (h • m) = τ g h • m`
(`TauCeti.multiplierRep_inr_smul`), and module homomorphisms intertwine these representations
(`TauCeti.map_multiplierRep`). For the Hecke algebra this is the inverse construction of the
equivalence between smooth representations and nondegenerate Hecke modules: `g` acts on a vector
fixed by `e_U` as `δ_g * e_U`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, Theorem 2, p. 12.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.2, Propositions 1–2, pp. 35–37.
-/

public section

namespace TauCeti

variable {A H G M : Type*} [CommSemiring A] [NonUnitalSemiring H] [Module A H]
  [IsScalarTower A H H] [SMulCommClass A H H] [IsIdempotented H] [Monoid G]
  (τ : Representation A G H) (hτ : ∀ (g : G) (x y : H), τ g (x * y) = τ g x * y)
  [AddCommMonoid M] [Module (Unitization A H) M] (hM : IsNondegenerate A H M)

omit [IsIdempotented H] in
include hτ in
/-- If `e • m = m` and `u * e = e`, then `τ g u • m = τ g e • m`. -/
theorem inr_smul_eq_of_mul_eq_of_smul_eq {e u : H} {m : M}
    (hm : (e : Unitization A H) • m = m) (hue : u * e = e) (g : G) :
    (τ g u : Unitization A H) • m = (τ g e : Unitization A H) • m := by
  conv_lhs => rw [← hm]
  rw [smul_smul, ← Unitization.inr_mul, ← hτ, hue]

/-- The action of `g : G` on a nondegenerate module: `g • m = τ g e • m` for an idempotent `e`
fixing `m`. Use `multiplierAction_eq` to compute it with any `e` fixing `m`. -/
noncomputable def multiplierAction (g : G) (m : M) : M :=
  (τ g (hM.exists_isIdempotentElem_forall_smul_eq {m}).choose : Unitization A H) • m

include hτ in
/-- `g • m = τ g e • m` for every `e : H` with `e • m = m`. -/
theorem multiplierAction_eq {e : H} {m : M} (hm : (e : Unitization A H) • m = m) (g : G) :
    multiplierAction τ hM g m = (τ g e : Unitization A H) • m := by
  classical
  have h₀ := (hM.exists_isIdempotentElem_forall_smul_eq {m}).choose_spec.2 m (by simp)
  obtain ⟨u, -, hu⟩ := IsIdempotented.exists_isIdempotentElem
    {e, (hM.exists_isIdempotentElem_forall_smul_eq {m}).choose}
  rw [multiplierAction, ← inr_smul_eq_of_mul_eq_of_smul_eq τ hτ h₀ (hu _ (by simp)).1,
    inr_smul_eq_of_mul_eq_of_smul_eq τ hτ hm (hu _ (by simp)).1]

variable [Module A M] [IsScalarTower A (Unitization A H) M]

/-- **The representation of `G` on a nondegenerate module** given by the left multipliers `τ`:
`g • m = τ g e • m` for any idempotent `e : H` with `e • m = m`. -/
noncomputable def multiplierRep : Representation A G M where
  toFun g :=
    { toFun := multiplierAction τ hM g
      map_add' m₁ m₂ := by
        classical
        obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m₁, m₂}
        have h₁ := he m₁ (by simp)
        have h₂ := he m₂ (by simp)
        rw [multiplierAction_eq τ hτ hM h₁, multiplierAction_eq τ hτ hM h₂,
          multiplierAction_eq τ hτ hM (by rw [smul_add, h₁, h₂]), smul_add]
      map_smul' a m := by
        obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m}
        have hm := he m (by simp)
        rw [multiplierAction_eq τ hτ hM hm, RingHom.id_apply,
          multiplierAction_eq τ hτ hM (by rw [smul_comm, hm]), smul_comm] }
  map_one' := by
    ext m
    obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m}
    have hm := he m (by simp)
    simp [multiplierAction_eq τ hτ hM hm, hm]
  map_mul' g₁ g₂ := by
    ext m
    obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m}
    have hm := he m (by simp)
    obtain ⟨u, -, hu⟩ := IsIdempotented.exists_isIdempotentElem {τ g₂ e}
    have hue : u * τ g₂ e = τ g₂ e := (hu _ (by simp)).1
    have hu' : (u : Unitization A H) • (τ g₂ e : Unitization A H) • m =
        (τ g₂ e : Unitization A H) • m := by
      rw [smul_smul, ← Unitization.inr_mul, hue]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp]
    rw [multiplierAction_eq τ hτ hM hm, multiplierAction_eq τ hτ hM hm,
      multiplierAction_eq τ hτ hM hu', smul_smul, ← Unitization.inr_mul, ← hτ, hue,
      map_mul, mul_apply_eq_comp]

/-- `g • m = τ g e • m` for every `e : H` with `e • m = m`. -/
theorem multiplierRep_apply_of_smul_eq {e : H} {m : M} (hm : (e : Unitization A H) • m = m)
    (g : G) : multiplierRep τ hτ hM g m = (τ g e : Unitization A H) • m :=
  multiplierAction_eq τ hτ hM hm g

/-- `g • (h • m) = τ g h • m`. -/
@[simp]
theorem multiplierRep_inr_smul (g : G) (h : H) (m : M) :
    multiplierRep τ hτ hM g ((h : Unitization A H) • m) = (τ g h : Unitization A H) • m := by
  obtain ⟨e, -, he⟩ := IsIdempotented.exists_isIdempotentElem {h}
  have heh : e * h = h := (he h (by simp)).1
  rw [multiplierRep_apply_of_smul_eq τ hτ hM (e := e) (by rw [smul_smul, ← Unitization.inr_mul,
    heh]), smul_smul, ← Unitization.inr_mul, ← hτ, heh]

/-- Module homomorphisms between nondegenerate modules intertwine the representations
`multiplierRep`. -/
theorem map_multiplierRep {N : Type*} [AddCommMonoid N] [Module (Unitization A H) N] [Module A N]
    [IsScalarTower A (Unitization A H) N] (hN : IsNondegenerate A H N)
    (f : M →ₗ[Unitization A H] N) (g : G) (m : M) :
    f (multiplierRep τ hτ hM g m) = multiplierRep τ hτ hN g (f m) := by
  obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq {m}
  have hm := he m (by simp)
  rw [multiplierRep_apply_of_smul_eq τ hτ hM hm, map_smul,
    multiplierRep_apply_of_smul_eq τ hτ hN (by rw [← map_smul, hm])]

section Functor

open CategoryTheory

universe w

variable {A H G : Type*} [CommRing A] [NonUnitalRing H] [Module A H] [IsScalarTower A H H]
  [SMulCommClass A H H] [IsIdempotented H] [Monoid G] (τ : Representation A G H)
  (hτ : ∀ (g : G) (x y : H), τ g (x * y) = τ g x * y)

variable (A H) in
/-- The `A`-module structure of a module over the unitization `A ⊕ H`, through the inclusion
`A → A ⊕ H`. -/
abbrev moduleOfUnitization (M : Type*) [AddCommMonoid M] [Module (Unitization A H) M] :
    Module A M :=
  Module.compHom M (algebraMap A (Unitization A H))

omit [IsIdempotented H] in
/-- The `A`-module structure `moduleOfUnitization` makes `A → A ⊕ H` a scalar tower. -/
theorem isScalarTower_moduleOfUnitization (M : Type*) [AddCommMonoid M]
    [Module (Unitization A H) M] :
    letI := moduleOfUnitization A H M
    IsScalarTower A (Unitization A H) M :=
  letI := moduleOfUnitization A H M
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- The representation `multiplierRep` on the underlying `A`-module of a nondegenerate module,
bundled as an object of `Rep A G`. -/
@[expose] noncomputable def NondegMod.multiplierRepObj (M : NondegMod.{w} A H) : Rep.{w} A G :=
  letI := moduleOfUnitization A H M.obj
  haveI := isScalarTower_moduleOfUnitization (A := A) (H := H) M.obj
  Rep.of (multiplierRep τ hτ M.isNondegenerate)

/-- On `NondegMod.multiplierRepObj τ hτ M`, `g • m = τ g e • m` for every `e : H` with
`e • m = m`. -/
theorem NondegMod.multiplierRepObj_ρ_apply_of_smul_eq (M : NondegMod.{w} A H) {e : H} {m : M.obj}
    (hm : (e : Unitization A H) • m = m) (g : G) :
    (NondegMod.multiplierRepObj τ hτ M).ρ g m = (τ g e : Unitization A H) • m :=
  letI := moduleOfUnitization A H M.obj
  haveI := isScalarTower_moduleOfUnitization (A := A) (H := H) M.obj
  multiplierRep_apply_of_smul_eq τ hτ M.isNondegenerate hm g

/-- For `m : M`, the map `h ↦ h • m` from `H` to `NondegMod.multiplierRepObj τ hτ M` intertwines
`τ` with the representation `g • m = τ g e • m`. -/
@[expose] noncomputable def NondegMod.smulIntertwiningMap (M : NondegMod.{w} A H) (m : M.obj) :
    τ.IntertwiningMap (NondegMod.multiplierRepObj τ hτ M).ρ :=
  letI := moduleOfUnitization A H M.obj
  haveI := isScalarTower_moduleOfUnitization (A := A) (H := H) M.obj
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    { toFun h := ((h : Unitization A H) • m : M.obj)
      map_add' h₁ h₂ := by
        rw [Unitization.inr_add, add_smul]
        rfl
      map_smul' a h := by
        change ((a • h : H) : Unitization A H) • m =
          algebraMap A (Unitization A H) a • (h : Unitization A H) • m
        rw [smul_smul, ← Algebra.smul_def, Unitization.inr_smul] }
    fun g h ↦ (multiplierRep_inr_smul τ hτ M.isNondegenerate g h m).symm

/-- `NondegMod.smulIntertwiningMap τ hτ M m` is `h ↦ h • m`. -/
theorem NondegMod.smulIntertwiningMap_apply (M : NondegMod.{w} A H) (m : M.obj) (h : H) :
    NondegMod.smulIntertwiningMap τ hτ M m h = ((h : Unitization A H) • m : M.obj) :=
  rfl

/-- The functor `NondegMod A H ⥤ Rep A G` sending a nondegenerate module to its underlying
`A`-module with the representation `g • m = τ g e • m`, for `e` an idempotent fixing `m`. -/
@[expose] noncomputable def NondegMod.multiplierRepFunctor : NondegMod.{w} A H ⥤ Rep.{w} A G where
  obj M := NondegMod.multiplierRepObj τ hτ M
  map {M N} f :=
    letI := moduleOfUnitization A H M.obj
    haveI := isScalarTower_moduleOfUnitization (A := A) (H := H) M.obj
    letI := moduleOfUnitization A H N.obj
    haveI := isScalarTower_moduleOfUnitization (A := A) (H := H) N.obj
    Rep.ofHom ((f.hom.hom.restrictScalars A).intertwiningMap_of_isIntertwiningMap _ _
      fun g m ↦ map_multiplierRep τ hτ M.isNondegenerate N.isNondegenerate f.hom.hom g m)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `NondegMod.multiplierRepFunctor` is the identity on underlying vectors. -/
@[simp]
theorem NondegMod.multiplierRepFunctor_map_hom_apply {M N : NondegMod.{w} A H} (f : M ⟶ N)
    (m : M.obj) :
    ((NondegMod.multiplierRepFunctor τ hτ).map f).hom m = f.hom.hom m :=
  rfl

end Functor

end TauCeti
