/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.AlternatingZero
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.ActionKoszulExact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.DimensionShift
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-!
# The alternating comparison is a quasi-isomorphism

For a commuting generating set admitting integer coordinates the
comparison from inhomogeneous cochains to action Koszul cochains is a
quasi-isomorphism. Dimension shifting applies to the natural transformation
because both complexes are exact on coinduced coefficients in positive
degrees.
-/

public section

namespace TauCeti

open CategoryTheory HomologicalComplex HomologicalComplex.HomologySequence
  _root_.Rep _root_.groupCohomology

universe u

variable {ι : Type} [LinearOrder ι] {k G : Type u} [CommRing k] [Group G]
  (g : ι → G) (hg : Pairwise fun i j ↦ Commute (g i) (g j))

theorem alternatingMap_connecting {S : ShortComplex (Rep.{u} k G)} (hs : S.ShortExact)
    (n : ℕ) :
    (map_cochainsFunctor_shortExact hs).δ n (n + 1) rfl ≫
        homologyMap (alternatingMap S.X₁ g hg) (n + 1) =
      homologyMap (alternatingMap S.X₃ g hg) n ≫
        (actionKoszul_shortExact g hg hs).δ n (n + 1) rfl :=
  HomologicalComplex.HomologySequence.δ_naturality
    (S.mapNatTrans (alternatingComparison k g hg))
    (map_cochainsFunctor_shortExact hs) (actionKoszul_shortExact g hg hs) n (n + 1) rfl

variable [Finite ι] (h : Subgroup.closure (Set.range g) = ⊤)
  (c : ι → G → ℤ) (hc : ∀ i j x, c i (x * g j) = c i x + if j = i then 1 else 0)

include h hc in
theorem quasiIso_alternatingMap (A : Rep.{u} k G) : QuasiIso (alternatingMap A g hg) := by
  rw [quasiIso_iff]
  intro n
  induction n generalizing A with
  | zero => exact quasiIsoAt_alternatingMap_zero A g hg h
  | succ n ih =>
    let S := dimensionShiftUpSES A
    have hs := map_cochainsFunctor_shortExact (dimensionShiftUpSES_shortExact A)
    have ht := actionKoszul_shortExact g hg (dimensionShiftUpSES_shortExact A)
    let φ := S.mapNatTrans (alternatingComparison k g hg)
    have hm : IsIso (homologyMap φ.τ₂ n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp (ih (coindBot k G A.V))
    have hr : IsIso (homologyMap φ.τ₃ n) :=
      (quasiIsoAt_iff_isIso_homologyMap _ _).mp (ih (dimensionShiftUp A))
    have hm' : Mono (homologyMap φ.τ₂ (n + 1)) :=
      (isZero_coindBot_succ (k := k) (G := G) A.V n).mono _
    have : Mono (homologyMap φ.τ₁ (n + 1)) :=
      mono_homologyMap_τ₁ φ hs ht _ (fun j hj ↦ by
        obtain rfl : j = n := Nat.succ.inj hj
        infer_instance) (fun j hj ↦ by
        obtain rfl : j = n := Nat.succ.inj hj
        infer_instance) hm'
    have := ht.epi_δ n (n + 1) rfl
      (actionKoszul_coindBot_exactAt (k := k) A.V g hg c hc n).isZero_homology
    have : Epi (homologyMap φ.τ₁ (n + 1)) :=
      epi_of_epi_fac (HomologicalComplex.HomologySequence.δ_naturality φ hs ht n (n + 1) rfl)
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
      (isIso_of_mono_of_epi (homologyMap φ.τ₁ (n + 1)))

end TauCeti
