/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Period-trivialized cocycles and admissible extensions

For a representation `ρ` of a monoid `G` on a vector space `V` over a field `F` and a commutative
`F`-algebra `B` equipped with a `G`-action by `F`-algebra endomorphisms, a `B`-trivialized cocycle
(generalizing Bloch–Kato crystalline cocycles `Z_f(T)`) is a map `c : G → V` such that `1 ⊗ c g`
is a coboundary `ρ.periodAction B g y - y` for a single period `y ∈ B ⊗[F] V`. When `B` is
nontrivial, every such map satisfies the `1`-cocycle identities, so any `F`-linear family
`a : W →ₗ[F] ρ.periodCocycles B` defines an extension `ρ.cocycleExtension a` of the trivial
representation `W` by `ρ`, preserving surjectivity of `periodComparison B E`.

## Main definitions and results

* `Representation.periodCocycles`, `Representation.mem_periodCocycles_iff`: the `F`-submodule of
  maps `G → V` becoming coboundaries in `B ⊗[F] V`.
* `Representation.coboundary_mem_periodCocycles`, `Representation.comp_mem_periodCocycles`:
  inclusion of coboundaries and functoriality under `G`-equivariant linear maps.
* `Representation.periodCocycles_apply_mul`, `Representation.periodCocycles_apply_one`: the
  `1`-cocycle identities when `B` is nontrivial.
* `Representation.cocycleExtension`, `Representation.cocycleExtension_apply`: the extension
  representation on `V × W` attached to `a : W →ₗ[F] ρ.periodCocycles B`.
* `Representation.periodComparison_surjective_cocycleExtension`: surjectivity of
  `periodComparison B E` passes from `ρ` to `ρ.cocycleExtension a`.

## References

* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, in *The Grothendieck
  Festschrift*, Vol. I, Progr. Math. **86** (1990), 333–400.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.crysCocycles`) and
`src/Lib/PadicHodge/BlochKato.lean` (`New.Period.crysCocycles.comp_mem`,
`New.Period.crysCocycles.coboundary_mem`, `New.Period.crysCocycles.apply_mul`,
`New.Period.extensionRep`, `New.Period.isAdmissible_extensionRep`), in the
`Representation.periodInvariants` and `Representation.periodComparison` framework.
-/

public section

open Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B : Type*) {V : Type*} [Field F] [Monoid G]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

/-- The `F`-submodule of `B`-trivialized cocycles of `ρ`: maps `c : G → V` such that
`1 ⊗ c g = ρ.periodAction B g y - y` for some `y : B ⊗[F] V` and all `g : G`. -/
def periodCocycles (ρ : Representation F G V) : Submodule F (G → V) where
  carrier := {c | ∃ y : B ⊗[F] V, ∀ g, (1 : B) ⊗ₜ[F] c g = ρ.periodAction B g y - y}
  zero_mem' := ⟨0, fun g ↦ by simp⟩
  add_mem' := by
    rintro c₁ c₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    refine ⟨y₁ + y₂, fun g ↦ ?_⟩
    simp only [Pi.add_apply, tmul_add, hy₁ g, hy₂ g, map_add]
    abel
  smul_mem' := by
    rintro r c ⟨y, hy⟩
    refine ⟨algebraMap F B r • y, fun g ↦ ?_⟩
    simp only [Pi.smul_apply, tmul_smul, ← algebraMap_smul B r, hy g, map_smulₛₗ,
      MulSemiringAction.toRingHom_apply, smul_algebraMap, smul_sub]

variable {B}

/-- A map `c : G → V` lies in `ρ.periodCocycles B` if and only if `1 ⊗ c` is a coboundary in
`B ⊗[F] V`. -/
@[simp]
theorem mem_periodCocycles_iff {ρ : Representation F G V} {c : G → V} :
    c ∈ ρ.periodCocycles B ↔ ∃ y : B ⊗[F] V, ∀ g, (1 : B) ⊗ₜ[F] c g = ρ.periodAction B g y - y :=
  Iff.rfl

/-- Every coboundary `g ↦ ρ g v - v` lies in `ρ.periodCocycles B`. -/
theorem coboundary_mem_periodCocycles (ρ : Representation F G V) (v : V) :
    (fun g : G ↦ ρ g v - v) ∈ ρ.periodCocycles B :=
  ⟨(1 : B) ⊗ₜ[F] v, fun g ↦ by simp [tmul_sub]⟩

/-- Functoriality of `periodCocycles`: a `G`-equivariant linear map `f : V →ₗ[F] W` sends
`B`-trivialized cocycles of `ρ` to `B`-trivialized cocycles of `σ`. -/
theorem comp_mem_periodCocycles {W : Type*} [AddCommGroup W] [Module F W]
    {ρ : Representation F G V} {σ : Representation F G W} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (f : V →ₗ[F] W) (hf : ∀ g v, f (ρ g v) = σ g (f v)) :
    f ∘ c ∈ σ.periodCocycles B := by
  obtain ⟨y, hy⟩ := hc
  have hcomm (g : G) (x : B ⊗[F] V) :
      f.baseChange B (ρ.periodAction B g x) = σ.periodAction B g (f.baseChange B x) := by
    induction x using TensorProduct.inductionOn with
    | tmul b v => simp [hf]
    | add _ _ hx₁ hx₂ => simp only [map_add, hx₁, hx₂]
  refine ⟨f.baseChange B y, fun g ↦ ?_⟩
  have h := congrArg (f.baseChange B) (hy g)
  simpa only [Function.comp_apply, LinearMap.baseChange_tmul, map_sub, hcomm] using h

section Nontrivial

variable [Nontrivial B]

/-- When `B` is nontrivial, every `B`-trivialized cocycle satisfies
`c (g * h) = c g + ρ g (c h)`. -/
theorem periodCocycles_apply_mul {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) (g h : G) : c (g * h) = c g + ρ g (c h) := by
  obtain ⟨y, hy⟩ := hc
  have h_tmul : (1 : B) ⊗ₜ[F] c (g * h) = (1 : B) ⊗ₜ[F] (c g + ρ g (c h)) := by
    calc (1 : B) ⊗ₜ[F] c (g * h) = ρ.periodAction B (g * h) y - y := hy (g * h)
      _ = (ρ.periodAction B g y - y) + ρ.periodAction B g (ρ.periodAction B h y - y) := by
            rw [map_sub, ← periodAction_mul_apply]; abel
      _ = (1 : B) ⊗ₜ[F] c g + ρ.periodAction B g ((1 : B) ⊗ₜ[F] c h) := by rw [hy g, hy h]
      _ = (1 : B) ⊗ₜ[F] (c g + ρ g (c h)) := by simp [tmul_add]
  have : Module.Free F V := .of_divisionRing F V
  let b := Module.Free.chooseBasis F V
  refine b.repr.injective (Finsupp.ext fun i ↦ RingHom.injective (algebraMap F B) ?_)
  have hi := congrArg (fun z ↦ (Algebra.TensorProduct.basis B b).repr z i) h_tmul
  simpa [Algebra.TensorProduct.basis_repr_tmul, Algebra.algebraMap_eq_smul_one] using hi

/-- When `B` is nontrivial, every `B`-trivialized cocycle vanishes at `1`. -/
theorem periodCocycles_apply_one {ρ : Representation F G V} {c : G → V}
    (hc : c ∈ ρ.periodCocycles B) : c 1 = 0 := by
  simpa using periodCocycles_apply_mul hc 1 1

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The extension of the trivial representation on `W` by `ρ` defined by an `F`-linear family
`a : W →ₗ[F] ρ.periodCocycles B`, acting on `V × W` by `g (v, w) = (ρ g v + a w g, w)`. -/
def cocycleExtension (ρ : Representation F G V) (a : W →ₗ[F] ρ.periodCocycles B) :
    Representation F G (V × W) where
  toFun g :=
    ((ρ g).coprod ((LinearMap.proj g).comp ((ρ.periodCocycles B).subtype.comp a))).prod
      (LinearMap.snd F V W)
  map_one' := by ext x <;> simp [periodCocycles_apply_one (a _).property]
  map_mul' g h := by ext x <;> simp [periodCocycles_apply_mul (a _).property, add_comm]

/-- Evaluating `cocycleExtension` on a pair `(v, w)`. -/
@[simp]
theorem cocycleExtension_apply (ρ : Representation F G V) (a : W →ₗ[F] ρ.periodCocycles B)
    (g : G) (x : V × W) :
    ρ.cocycleExtension a g x = (ρ g x.fst + (a x.snd : G → V) g, x.snd) := by
  rfl

/-- Surjectivity of Fontaine's comparison map `periodComparison B E` passes from `ρ` to any
cocycle extension `ρ.cocycleExtension a` defined by `B`-trivialized cocycles. -/
theorem periodComparison_surjective_cocycleExtension {E : Type*} [CommSemiring E] [Algebra E B]
    [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V)
    (a : W →ₗ[F] ρ.periodCocycles B) (hρ : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective ((ρ.cocycleExtension a).periodComparison B E) := by
  let i : B ⊗[F] V →ₗ[B] B ⊗[F] (V × W) := (LinearMap.inl F V W).baseChange B
  have hi (g : G) (z : B ⊗[F] V) :
      (ρ.cocycleExtension a).periodAction B g (i z) = i (ρ.periodAction B g z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b v => simp [i, LinearMap.inl_apply]
    | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
  have himg (x : B ⊗[F] V) :
      i x ∈ LinearMap.range ((ρ.cocycleExtension a).periodComparison B E) := by
    obtain ⟨u, rfl⟩ := hρ x
    induction u using TensorProduct.inductionOn with
    | add _ _ hu₁ hu₂ => simpa only [map_add] using add_mem hu₁ hu₂
    | tmul b d =>
      have hd : i d.val ∈ (ρ.cocycleExtension a).periodInvariants B E :=
        (ρ.cocycleExtension a).mem_periodInvariants_iff.mpr fun g ↦ by
          rw [hi, ρ.mem_periodInvariants_iff.mp d.property g]
      exact ⟨b ⊗ₜ ⟨i d.val, hd⟩, by simp only [periodComparison_tmul, map_smul]⟩
  have hone (x : V × W) :
      (1 : B) ⊗ₜ[F] x ∈ LinearMap.range ((ρ.cocycleExtension a).periodComparison B E) := by
    obtain ⟨y, hy⟩ := (a x.snd).property
    have hfix : (1 : B) ⊗ₜ[F] ((0 : V), x.snd) - i y ∈
        (ρ.cocycleExtension a).periodInvariants B E :=
      (ρ.cocycleExtension a).mem_periodInvariants_iff.mpr fun g ↦ by
        rw [map_sub, hi, ← add_eq_of_eq_sub (hy g), map_add]
        simp only [periodAction_tmul, smul_one, cocycleExtension_apply, map_zero, zero_add, i,
          LinearMap.baseChange_tmul, LinearMap.inl_apply]
        rw [← sub_sub, ← tmul_sub, Prod.mk_sub_mk, sub_self, sub_zero]
    have hsplit : (1 : B) ⊗ₜ[F] x =
        i ((1 : B) ⊗ₜ[F] x.fst + y) + ((1 : B) ⊗ₜ[F] ((0 : V), x.snd) - i y) := by
      rw [map_add, add_add_sub_cancel, LinearMap.baseChange_tmul, LinearMap.inl_apply,
        ← tmul_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact add_mem (himg _) ⟨(1 : B) ⊗ₜ ⟨_, hfix⟩, by simp only [periodComparison_tmul, one_smul]⟩
  exact fun z ↦ TensorProduct.inductionOn (motive := fun z ↦
      z ∈ LinearMap.range ((ρ.cocycleExtension a).periodComparison B E)) z
    (fun b x ↦ by
      simpa only [smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem _ b (hone x))
    (fun _ _ ha hb ↦ add_mem ha hb)

end Nontrivial

end Representation
