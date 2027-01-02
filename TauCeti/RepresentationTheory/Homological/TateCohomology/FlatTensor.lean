/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RepresentationTheory.Homological.TateCohomology.IsoCriterion
import TauCeti.RepresentationTheory.Homological.TateCohomology.NakayamaRim
import TauCeti.RepresentationTheory.Homological.TateCohomology.Coinduced
import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Tensoring a cohomological isomorphism with a flat module

Let `f : X ⟶ B` be a morphism of representations of a finite group `G` which is bijective on the
Tate cohomology of every subgroup. Then `M ⊗ f` is bijective on the Tate cohomology of `G` for every
representation `M` whose underlying module is flat. The coefficient ring is a principal ideal domain
of characteristic zero in which every prime number is a unit or generates a maximal ideal.

## Main statements

* `TauCeti.TateCohomology.map_whiskerLeft_f_bijective_of_flat`: the case in which `f` is the first
  map of a short exact sequence.
* `TauCeti.TateCohomology.map_whiskerLeft_bijective_of_flat`: the statement above.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- **Tensoring the first map of a short exact sequence with a flat module.** If the first map of a
short exact sequence is bijective on the Tate cohomology of every subgroup, then its tensor product
with a flat module is bijective on Tate cohomology. The general case is
`map_whiskerLeft_bijective_of_flat`. -/
theorem map_whiskerLeft_f_bijective_of_flat [Fintype G] [IsDomain k]
    [IsPrincipalIdealRing k] [CharZero k]
    (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
    (hf : ∀ (S : Subgroup G) [Fintype S] (n : ℤ),
      Function.Bijective ((tateCohomologyFunctor n).map ((resFunctor S.subtype).map T.f)))
    (M : Rep k G) [Module.Flat k M.V] (n : ℤ) :
    Function.Bijective ((tateCohomologyFunctor n).map (M ◁ T.f)) := by
  have hC (S : Subgroup G) [Fintype S] (m : ℤ) :
      IsZero (tateCohomology (Rep.res S.subtype T.X₃) m) :=
    isZero_X₃_of_surjective_of_injective ((shortExact_res S.subtype).2 hT) m (m + 1) rfl
      (hf S m).2 (hf S (m + 1)).1
  have hMC (m : ℤ) : IsZero (tateCohomology (M ⊗ T.X₃) m) := by
    let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
    exact (isZero_res_tensor_of_isZero_res_of_flat_left hk T.X₃ hC M ⊤ m).of_iso
      ((resIso (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G) m).app _).symm
  have hMT := shortExact_map_tensorLeft_of_flat hT M
  exact ⟨map_f_injective_of_isZero_X₃ hMT (n - 1) n (sub_add_cancel n 1) (hMC (n - 1)),
    map_f_surjective_of_isZero_X₃ hMT n (hMC n)⟩

/-- **Tensoring a cohomological isomorphism with a flat module.** If `f : X ⟶ B` is bijective on the
Tate cohomology of every subgroup and `M` is flat over `k`, then `M ⊗ f` is bijective on Tate
cohomology. The ring `k` is a principal ideal domain of characteristic zero in which every prime
number is a unit or generates a maximal ideal, for instance `ℤ`. -/
theorem map_whiskerLeft_bijective_of_flat [Fintype G] [IsDomain k] [IsPrincipalIdealRing k]
    [CharZero k] (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    {X B : Rep k G} (f : X ⟶ B)
    (hf : ∀ (S : Subgroup G) [Fintype S] (n : ℤ),
      Function.Bijective ((tateCohomologyFunctor n).map ((resFunctor S.subtype).map f)))
    (M : Rep k G) [Module.Flat k M.V] (n : ℤ) :
    Function.Bijective ((tateCohomologyFunctor n).map (M ◁ f)) := by
  -- Replace `f` by the monomorphism `X ⟶ B ⊞ Coind X`, whose cokernel is cohomologically trivial.
  let l := biprod.lift f (coindBotUnit X)
  have hT : (ShortComplex.cokernelSequence l).ShortExact := TauCeti.cokernelSequence_shortExact _
  have hl (S : Subgroup G) [Fintype S] (m : ℤ) :
      Function.Bijective ((tateCohomologyFunctor m).map ((resFunctor S.subtype).map l)) := by
    have hfst : Function.Bijective ((tateCohomologyFunctor m).map ((resFunctor S.subtype).map
        (biprod.fst : B ⊞ coindBot k G X.V ⟶ B))) :=
      haveI := (resFunctor S.subtype ⋙ tateCohomologyFunctor m).isIso_map_biprod_fst_of_isZero
        B (coindBot k G X.V) (isZero_res_coindBot S X.V m)
      ConcreteCategory.bijective_of_isIso
        ((resFunctor S.subtype ⋙ tateCohomologyFunctor m).map biprod.fst)
    refine (hfst.of_comp_iff' _).1 ?_
    rw [← ConcreteCategory.coe_comp, ← Functor.map_comp, ← Functor.map_comp, biprod.lift_fst]
    exact hf S m
  have hMl : Function.Bijective ((tateCohomologyFunctor n).map (M ◁ l)) :=
    map_whiskerLeft_f_bijective_of_flat hk hT hl M n
  have hMfst : Function.Bijective ((tateCohomologyFunctor n).map
      (M ◁ (biprod.fst : B ⊞ coindBot k G X.V ⟶ B))) :=
    haveI := (tensorLeft M ⋙ tateCohomologyFunctor n).isIso_map_biprod_fst_of_isZero
      B (coindBot k G X.V) (isZero_tensor_coindBot X.V M n)
    ConcreteCategory.bijective_of_isIso ((tensorLeft M ⋙ tateCohomologyFunctor n).map biprod.fst)
  have h : M ◁ f = M ◁ l ≫ M ◁ (biprod.fst : B ⊞ coindBot k G X.V ⟶ B) := by
    rw [← MonoidalCategory.whiskerLeft_comp, biprod.lift_fst]
  rw [h, Functor.map_comp, ConcreteCategory.coe_comp]
  exact hMfst.comp hMl

end TauCeti.TateCohomology
