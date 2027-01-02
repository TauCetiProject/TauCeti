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

/-!
# Tensoring a cohomological isomorphism with a flat module

Let `f : X ⟶ B` be a morphism of representations of a finite group `G` which is bijective on the
Tate cohomology of every subgroup. Then `M ⊗ f` is bijective on the Tate cohomology of `G` for every
representation `M` whose underlying module is flat. The coefficient ring is a principal ideal domain
of characteristic zero in which every prime number is a unit or generates a maximal ideal.

If `f` is the first map of a short exact sequence with last term `C`, flatness of `M` is not needed:
it is enough that `Tor₁(M, C) = 0`. The general case reduces to this one. As in the proof of
`TauCeti.TateCohomology.map_res_bijective_of_forall_isPGroup`, `f` is replaced by the monomorphism
`X ⟶ B ⊞ Coind X`.

## Main statements

* `TauCeti.TateCohomology.map_whiskerLeft_f_bijective_of_shortExact`: the case of a short exact
  sequence, for `Tor₁(M, C) = 0`.
* `TauCeti.TateCohomology.map_whiskerLeft_bijective_of_flat`: the statement above.
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- **Tensoring the first map of a short exact sequence.** Let the first map of a short exact
sequence `0 → X → B → C → 0` be bijective on the Tate cohomology of every subgroup. If
`Tor₁^k(M, C) = 0`, in the form of `Rep.isZero_res_tensor_of_isZero_res`, then its tensor product
with `M` is bijective on Tate cohomology. For flat `M` and an arbitrary morphism see
`map_whiskerLeft_bijective_of_flat`. -/
theorem map_whiskerLeft_f_bijective_of_shortExact [Fintype G] [IsDomain k]
    [IsPrincipalIdealRing k] [CharZero k]
    (hk : ∀ p : ℕ, p.Prime → IsUnit (p : k) ∨ (Ideal.span {(p : k)}).IsMaximal)
    {T : ShortComplex (Rep k G)} (hT : T.ShortExact)
    (hf : ∀ (S : Subgroup G) [Fintype S] (n : ℤ),
      Function.Bijective ((tateCohomologyFunctor n).map ((resFunctor S.subtype).map T.f)))
    (M : Rep k G)
    (hM : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
      (f : X →ₗ[k] Y) (g : Y →ₗ[k] T.X₃.V), Function.Injective f → Function.Exact f g →
        Function.Surjective g → Function.Injective (f.lTensor M.V))
    (n : ℤ) : Function.Bijective ((tateCohomologyFunctor n).map (M ◁ T.f)) := by
  have hC (S : Subgroup G) [Fintype S] (m : ℤ) :
      IsZero (tateCohomology (Rep.res S.subtype T.X₃) m) :=
    isZero_X₃_of_surjective_of_injective ((shortExact_res S.subtype).2 hT) m (m + 1) rfl
      (hf S m).2 (hf S (m + 1)).1
  have hMC (m : ℤ) : IsZero (tateCohomology (M ⊗ T.X₃) m) :=
    isZero_of_forall_isZero_res _ (isZero_res_tensor_of_isZero_res hk T.X₃ hC M hM) m
  have := hT.epi_g
  have hMT := shortExact_map_tensorLeft_of_injective hT.exact M <|
    hM T.f.hom.toLinearMap T.g.hom.toLinearMap ((mono_iff_injective T.f).1 hT.mono_f)
      ((exact_iff_function_exact T).1 hT.exact) ((epi_iff_surjective T.g).1 hT.epi_g)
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
  have hMl : Function.Bijective ((tateCohomologyFunctor n).map (M ◁ l)) :=
    map_whiskerLeft_f_bijective_of_shortExact hk hT
      (fun S _ m ↦ ⟨(map_res_lift_injective_iff f S m).2 (hf S m).1,
        (map_res_lift_surjective_iff f S m).2 (hf S m).2⟩)
      M (fun g _ hg _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap g hg) n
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
