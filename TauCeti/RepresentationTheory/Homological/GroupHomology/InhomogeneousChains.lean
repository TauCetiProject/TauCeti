/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Rep.Trivial.Basic
import TauCeti.LinearAlgebra.Finsupp.MapRange

/-!
# The modules of inhomogeneous chains

Let `G` be a group, `k` a commutative ring and `A` a representation of `G` over `k`. The
inhomogeneous chains `C(G; A)` of Mathlib have the terms `Gⁿ →₀ A`. If `A` is projective as a
`k`-module, for example if `A` is the trivial representation `k`, then each term is a projective
`k`-module (`groupHomology.projective_inhomogeneousChains_X`).

If moreover every `k`-module has projective dimension at most one, then the cycles `Zₙ` and the
quotients `Cₙ / Zₙ` are projective too
(`HomologicalComplex.projective_cycles_of_hasProjectiveDimensionLE_one`,
`HomologicalComplex.projective_cokernel_iCycles_of_hasProjectiveDimensionLE_one`). This is what the
algebraic universal coefficient sequences for the complex `C(G; A)` assume.

If `A` is a `k`-module with trivial action, then `C(G; A)` is the complex `C(G; k) ⊗ A`
(`groupHomology.trivialChainsTensorIso`), naturally in `A`
(`groupHomology.trivialChainsTensorIso_hom_naturality`).

If `f : A ⟶ B` and `g : B ⟶ C` compose to zero, so do the maps they induce on chains
(`groupHomology.chainsMap_chainsMap_eq_zero`), and if the differential of a chain `u` of `B` is the
image of a chain of `A`, then the image of `u` in the chains of `C` is a cycle
(`groupHomology.d_chainsMap_eq_zero`). This is one step of a zigzag through the chains of a complex
of representations.

The chains are exact in the coefficients: a surjection `A ⟶ B` and an exact sequence `A ⟶ B ⟶ C`
of representations give a surjection and an exact sequence of chains in every degree
(`groupHomology.chainsMap_id_f_surjective`, `groupHomology.chainsMap_id_f_exact`).

The projectivity is over `k`. For representations that are projective over the group algebra `k[G]`,
see `TauCeti.RepresentationTheory.Homological.GroupHomology.Flat`.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace groupHomology

/-- If `f : A ⟶ B` and `g : B ⟶ C` compose to zero, so do the maps they induce on chains. -/
theorem chainsMap_chainsMap_eq_zero {A B C : Rep.{u} k G} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    {n : ℕ} (y : (inhomogeneousChains A).X n) :
    (chainsMap (MonoidHom.id G) g).f n ((chainsMap (MonoidHom.id G) f).f n y) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← chainsMap_id_comp, hfg,
    chainsMap_zero, HomologicalComplex.zero_f]
  simp

/-- Let `f : A ⟶ B` and `g : B ⟶ C` compose to zero. If the differential of a chain `u` of `B` is
the image of a chain `y` of `A`, then the image of `u` in the chains of `C` is a cycle. -/
theorem d_chainsMap_eq_zero {A B C : Rep.{u} k G} {f : A ⟶ B} {g : B ⟶ C} (hfg : f ≫ g = 0)
    {m n : ℕ} {u : (inhomogeneousChains B).X m} {y : (inhomogeneousChains A).X n}
    (h : (inhomogeneousChains B).d m n u = (chainsMap (MonoidHom.id G) f).f n y) :
    (inhomogeneousChains C).d m n ((chainsMap (MonoidHom.id G) g).f m u) = 0 := by
  have h₁ := ConcreteCategory.congr_hom ((chainsMap (MonoidHom.id G) g).comm m n) u
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h,
    chainsMap_chainsMap_eq_zero hfg] at h₁

/-- A surjective map of representations induces surjections on chains. -/
theorem chainsMap_id_f_surjective {A B : Rep.{u} k G} {f : A ⟶ B}
    (hf : Function.Surjective f.hom) (n : ℕ) :
    Function.Surjective ((chainsMap (MonoidHom.id G) f).f n).hom := by
  rw [chainsMap_id_f_hom_eq_mapRange]
  exact Finsupp.mapRange_surjective _ (map_zero _) hf

/-- An exact sequence `A ⟶ B ⟶ C` of representations induces exact sequences of chains. -/
theorem chainsMap_id_f_exact {A B C : Rep.{u} k G} {f : A ⟶ B} {g : B ⟶ C}
    (h : Function.Exact f.hom g.hom) (n : ℕ) :
    Function.Exact ((chainsMap (MonoidHom.id G) f).f n).hom
      ((chainsMap (MonoidHom.id G) g).f n).hom := by
  rw [chainsMap_id_f_hom_eq_mapRange, chainsMap_id_f_hom_eq_mapRange]
  exact Finsupp.exact_mapRange (map_zero _) (map_zero _) h

/-- The inhomogeneous chains with coefficients in a representation that is projective over `k` are
projective `k`-modules. -/
instance projective_inhomogeneousChains_X (A : Rep.{u} k G) [Module.Projective k A] (n : ℕ) :
    Projective ((inhomogeneousChains A).X n) := by
  -- the `n`-chains are `ModuleCat.of k ((Fin n → G) →₀ A)` by definition of `inhomogeneousChains`
  have h : Projective (ModuleCat.of k ((Fin n → G) →₀ A)) := inferInstance
  exact h

section

variable (G) {A : Type u} [AddCommGroup A] [Module k A]

open scoped Classical in
variable (k A) in
/-- The isomorphism `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)`. -/
private def chainsTensorLEquiv (n : ℕ) : ((Fin n → G) →₀ k) ⊗[k] A ≃ₗ[k] ((Fin n → G) →₀ A) :=
  TensorProduct.finsuppScalarLeft k A (Fin n → G)

/-- The isomorphism `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)` sends `c ⊗ a` to the image of `c` under
`r ↦ r • a`. -/
private lemma chainsTensorLEquiv_tmul (n : ℕ) (c : (Fin n → G) →₀ k) (a : A) :
    chainsTensorLEquiv k G A n (c ⊗ₜ[k] a) =
      (chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G a)).f n c := by
  classical
  -- in the coordinate `i` both sides are `c i • a`
  refine Finsupp.ext fun i ↦ (TensorProduct.finsuppScalarLeft_apply_tmul_apply c a i).trans ?_
  exact (congrArg (fun F : ((Fin n → G) →₀ k) →ₗ[k] ((Fin n → G) →₀ A) ↦ F c i)
    (chainsMap_id_f_hom_eq_mapRange (A := Rep.trivial k G k) (B := Rep.trivial k G A) n
      (Rep.trivialToSpanSingleton G a))).symm

variable (A)

/-- The isomorphisms `(Gⁿ →₀ k) ⊗ A ≃ (Gⁿ →₀ A)` commute with the differentials. -/
private lemma chainsTensorLEquiv_comp_d (n : ℕ) :
    (chainsTensorLEquiv k G A (n + 1)).toModuleIso.hom ≫
        (inhomogeneousChains (Rep.trivial k G A)).d (n + 1) n =
      ((inhomogeneousChains (Rep.trivial k G k)).d (n + 1) n ▷ ModuleCat.of k A) ≫
        (chainsTensorLEquiv k G A n).toModuleIso.hom := by
  refine ModuleCat.hom_ext <| TensorProduct.ext' (M := (Fin (n + 1) → G) →₀ k) (N := A)
    fun c a ↦ ?_
  -- For fixed `a`, both sides are the chain map induced by `r ↦ r • a`. The value of a composite on
  -- `c ⊗ₜ a` and the rule `(g ▷ A) (c ⊗ₜ a) = g c ⊗ₜ a`, which is
  -- `ModuleCat.MonoidalCategory.whiskerRight_apply`, hold by definition. A rewrite does not match
  -- them, because the terms of `inhomogeneousChains` are the modules `(Fin n → G) →₀ k` only after
  -- unfolding.
  refine (congrArg ((inhomogeneousChains (Rep.trivial k G A)).d (n + 1) n)
    (chainsTensorLEquiv_tmul G (n + 1) c a)).trans ?_
  exact (ConcreteCategory.congr_hom ((chainsMap (A := Rep.trivial k G k)
    (B := Rep.trivial k G A) (MonoidHom.id G) (Rep.trivialToSpanSingleton G a)).comm (n + 1) n)
      c).trans (chainsTensorLEquiv_tmul G n _ a).symm

variable (k)

/-- **Chains with trivial coefficients**: the inhomogeneous chains with values in a module `A` with
trivial action are `C(G; k) ⊗ A`. -/
def trivialChainsTensorIso :
    ((tensorRight (ModuleCat.of k A)).mapHomologicalComplex _).obj
        (inhomogeneousChains (Rep.trivial k G k)) ≅
      inhomogeneousChains (Rep.trivial k G A) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (chainsTensorLEquiv k G A n).toModuleIso) <| by
    rintro _ n rfl
    exact chainsTensorLEquiv_comp_d G A n

variable {k A}

/-- The chain `c ⊗ a` corresponds to the image of the chain `c` under `r ↦ r • a`. -/
theorem trivialChainsTensorIso_hom_f_tmul (n : ℕ) (c : (Fin n → G) →₀ k) (a : A) :
    (trivialChainsTensorIso k G A).hom.f n (c ⊗ₜ[k] a) =
      (chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G a)).f n c :=
  chainsTensorLEquiv_tmul G n c a

/-- The isomorphism `C(G; k) ⊗ A ≅ C(G; A)` is natural in `A`. -/
@[reassoc]
theorem trivialChainsTensorIso_hom_naturality {B : Type u} [AddCommGroup B] [Module k B]
    (f : A →ₗ[k] B) :
    (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map (ModuleCat.ofHom f))
        (ComplexShape.down ℕ)).app (inhomogeneousChains (Rep.trivial k G k)) ≫
          (trivialChainsTensorIso k G B).hom =
      (trivialChainsTensorIso k G A).hom ≫
        chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <|
    TensorProduct.ext' (M := (Fin n → G) →₀ k) (N := A) fun c a ↦ ?_
  have h : chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G B) (MonoidHom.id G)
        (Rep.trivialToSpanSingleton G (f a)) =
      chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G A) (MonoidHom.id G)
          (Rep.trivialToSpanSingleton G a) ≫
        chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
          ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f)) :=
    (congrArg (fun φ : Rep.trivial k G k ⟶ Rep.trivial k G B ↦
      chainsMap (A := Rep.trivial k G k) (B := Rep.trivial k G B) (MonoidHom.id G) φ)
        (Rep.trivialToSpanSingleton_comp_trivialFunctor_map G f a).symm).trans
          (chainsMap_id_comp _ _)
  -- The left side is the value on `c ⊗ₜ f a` by the definition of a composite and by
  -- `ModuleCat.MonoidalCategory.whiskerLeft_apply`.
  refine (trivialChainsTensorIso_hom_f_tmul G n c (f a)).trans ?_
  refine (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h n) c).trans ?_
  exact (congrArg ((chainsMap (A := Rep.trivial k G A) (B := Rep.trivial k G B) (MonoidHom.id G)
    ((Rep.trivialFunctor k G).map (ModuleCat.ofHom f))).f n)
      (trivialChainsTensorIso_hom_f_tmul G n c a)).symm

end

end groupHomology
