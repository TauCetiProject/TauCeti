/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Derived
public import Mathlib.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.DerivedCategory.HomFromProjective.Basic
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.CategoryTheory.Generator.GeneratorCogenerator

/-!
# The Koszul object detects vanishing on its support

Let `E` have cohomology that is power torsion for each entry of a finite family `f`.
If all maps from shifts of the Koszul object of `f` to `E` vanish, then `E` is zero.
This is the affine supported generator property for the closed set cut out by `f`.

The proof adds the entries one at a time using the distinguished triangle of multiplication
by the last entry. For a scalar acting locally nilpotently on cohomology, exactness along
these triangles shows that it acts locally nilpotently on maps from any shifted Koszul object.
Power torsion and injectivity of multiplication by the last entry then allow that entry to be
deleted from the orthogonality condition.

## References

* [Stacks Project, Lemma 36.15.2](https://stacks.math.columbia.edu/tag/09IR)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe u w

namespace TauCeti.koszulDerived

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]
  {r : ℕ} {E : DerivedCategory (ModuleCat.{u} A)}

private theorem exists_pow_smul_eq_zero_single (x : A)
    (hE : ∀ d : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj E)
      (Submonoid.powers x))
    (d : ℤ) (a : (singleFunctor (ModuleCat A) d).obj (ModuleCat.of A A) ⟶ E) :
    ∃ k : ℕ, x ^ k • a = 0 := by
  let F := homologyFunctor (ModuleCat A) d
  let b := (singleFunctorCompHomologyFunctorIso (ModuleCat A) d).inv.app (ModuleCat.of A A)
  obtain ⟨k, hk⟩ := (Submodule.isTorsion'_powers_iff x).1 (hE d) ((b ≫ F.map a).hom (1 : A))
  refine ⟨k, (homologyFunctor_map_bijective_of_projective (ModuleCat.of A A) E d).1 ?_⟩
  rw [F.map_smul, F.map_zero, ← cancel_epi b, comp_zero, Linear.comp_smul]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact hk

/-- If every cohomology module of `E` is power torsion for `x`, so is the module of maps
from any shifted Koszul object to `E`. -/
theorem isTorsion'_shift_hom (f : Fin r → A) (x : A)
    (hE : ∀ d : ℤ, Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj E)
      (Submonoid.powers x)) (n : ℤ) :
    Module.IsTorsion' ((koszulDerived f)⟦n⟧ ⟶ E) (Submonoid.powers x) := by
  rw [Submodule.isTorsion'_powers_iff]
  induction r generalizing n with
  | zero =>
    intro a
    let b := (shiftFunctor _ n).mapIso (isoSingle f) ≪≫
      ((singleFunctors (ModuleCat A)).shiftIso n (-n) 0 (by omega)).app (ModuleCat.of A A)
    obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero_single x hE (-n) (b.inv ≫ a)
    exact ⟨k, (cancel_epi b.inv).1 (by simpa [Linear.comp_smul] using hk)⟩
  | succ r ih =>
    intro a
    obtain ⟨j, δ, h⟩ := exists_distinguished_triangle f
    let T := Triangle.mk (f (Fin.last r) • 𝟙 (koszulDerived (Fin.init f))) j δ
    let S := (Triangle.shiftFunctor _ n).obj T
    have hS : S ∈ distTriang _ := Triangle.shift_distinguished T h n
    obtain ⟨k, hk⟩ := ih (Fin.init f) n (S.mor₂ ≫ a)
    obtain ⟨b, hb⟩ := S.yoneda_exact₃ hS (x ^ k • a)
      (by simpa only [Linear.comp_smul] using hk)
    let c := (shiftFunctorAdd _ n (1 : ℤ)).app (koszulDerived (Fin.init f))
    obtain ⟨l, hl⟩ := ih (Fin.init f) (n + 1) (c.hom ≫ b)
    have hl' : x ^ l • b = 0 := (cancel_epi c.hom).1 (by simpa [Linear.comp_smul] using hl)
    exact ⟨l + k, by rw [pow_add, mul_smul, hb, ← Linear.comp_smul, hl', comp_zero]⟩

/-- On objects with cohomology power torsion for each entry of `f`, orthogonality to
every integer shift of the Koszul object implies vanishing. -/
theorem isZero_of_forall_shift_hom_eq_zero (f : Fin r → A)
    (hE : ∀ (i : Fin r) (d : ℤ), Module.IsTorsion' ((homologyFunctor (ModuleCat A) d).obj E)
      (Submonoid.powers (f i)))
    (h : ∀ (n : ℤ) (a : (koszulDerived f)⟦n⟧ ⟶ E), a = 0) : IsZero E := by
  induction r with
  | zero =>
    have hA : IsSeparator (ModuleCat.of A A) :=
      (ModuleCat.isSeparator.{u} A).of_iso (Shrink.linearEquiv A A).toModuleIso
    apply isZero_of_isSeparator_of_forall_shift_projective_hom_eq_zero E (ModuleCat.of A A) hA
    intro n a
    let b := (shiftFunctor _ n).mapIso (isoSingle f)
    exact (cancel_epi b.hom).1 (by simpa using h n (b.hom ≫ a))
  | succ r ih =>
    apply ih (Fin.init f) (fun i d ↦ hE i.castSucc d)
    intro n a
    let x := f (Fin.last r)
    obtain ⟨j, δ, hT⟩ := exists_distinguished_triangle f
    let T := Triangle.mk (x • 𝟙 (koszulDerived (Fin.init f))) j δ
    let S := (Triangle.shiftFunctor _ n).obj T
    have hS : S ∈ distTriang _ := Triangle.shift_distinguished T hT n
    have hz (b : (koszulDerived (Fin.init f))⟦n⟧ ⟶ E) (hb : x • b = 0) : b = 0 := by
      have hSb : S.mor₁ ≫ b = 0 := by
        let K := koszulDerived (Fin.init f)
        let F := shiftFunctor (DerivedCategory (ModuleCat.{u} A)) n
        have hm := (Functor.linear_iff A F).1 inferInstance K x
        -- Write the first map of the shifted triangle with its sign.
        change (n.negOnePow • F.map (x • 𝟙 K)) ≫ b = 0
        calc
          _ = (n.negOnePow • (x • 𝟙 (F.obj K))) ≫ b :=
            congrArg (fun g ↦ (n.negOnePow • g) ≫ b) hm
          _ = 0 := by
            rw [Linear.units_smul_comp, Linear.smul_comp]
            exact (congrArg (fun g ↦ n.negOnePow • (x • g)) (Category.id_comp b)).trans
              (by rw [hb, smul_zero])
      obtain ⟨c, rfl⟩ := S.yoneda_exact₂ hS b hSb
      rw [h n c, comp_zero]
    obtain ⟨k, hk⟩ := (Submodule.isTorsion'_powers_iff x).1
      (isTorsion'_shift_hom (Fin.init f) x (hE (Fin.last r)) n) a
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      apply ih
      apply hz
      simpa only [pow_succ', mul_smul] using hk

end TauCeti.koszulDerived
