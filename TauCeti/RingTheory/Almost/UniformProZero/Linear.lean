/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.UniformProZero

/-!
# Uniform annihilation under linear functors

Let `f : L ⟶ F` be a uniform almost-pro-isomorphism from a constant module tower. After
applying any linear functor termwise, both the kernel and the cokernel towers are uniformly
almost-pro-zero with the original constants. The new kernels need only satisfy the transition
bound, even though the original kernels are almost zero termwise.

The key is a version of `CategoryTheory.Functor.HasScaledProInverse` with a prescribed
transition, following the argument of `Functor.hasScaledProInverse_of_isProTorsionBy`.
At level `n`, multiplication by an element of the almost ideal descends from `L` to the
image of `fₙ`. Composing with a scaled transition into this image costs no extra steps
in the tower. This gives the uniformity needed when applying cohomology of a derived tensor
product in Bhatt, *On the direct summand conjecture and its derived variant*, Remark 4.3.
-/

public section

open CategoryTheory Limits Opposite

universe u v w

namespace TauCeti.Almost.BasicSetup.IsUniformAlmostProIso

variable {V : Type u} [CommRing V] {S : BasicSetup V} {g : ℕ → V} {c : ℕ → ℕ}
  {L : ModuleCat.{v} V} {F : ModuleTower.{v} V} {f : (Functor.const ℕᵒᵖ).obj L ⟶ F}

/-- At the prescribed offset `c k` there is a map `F_{n + c k} → L` whose composites with the
structure maps are the identity on `L` and the transition to `F_n`, both scaled by `g k * ε`. -/
theorem exists_scaledInverse (hf : S.IsUniformAlmostProIso g c f) (k n : ℕ)
    {ε : V} (hε : ε ∈ S.ideal) :
    ∃ s : F.obj (op (n + c k)) ⟶ L,
      f.app (op (n + c k)) ≫ s = (g k * ε) • 𝟙 L ∧
      s ≫ f.app (op n) = (g k * ε) • F.map (homOfLE (Nat.le_add_right n (c k))).op := by
  obtain ⟨hker, hcoker⟩ := (isUniformAlmostProIso_iff f).mp hf
  refine S.mul_induction_on hε (fun a ha b hb ↦ ?_) fun x y hx hy ↦ ?_
  · let φ := (f.app (op n)).hom
    let u := (homOfLE (Nat.le_add_right n (c k))).op
    -- The kernel bound makes the surjection onto the image an almost isomorphism.
    have hφ : S.IsAlmostIso φ.rangeRestrict := by
      rw [isAlmostIso_iff, LinearMap.ker_rangeRestrict, LinearMap.range_rangeRestrict]
      exact ⟨hker n, S.isAlmostZero_of_subsingleton⟩
    obtain ⟨d, hd, hd'⟩ := hφ.exists_comp_eq_smul_id hb
    -- The cokernel bound puts precisely this scaled transition in the image.
    let l := ((g k * a) • (F.map u).hom).codRestrict (LinearMap.range φ)
      (by simpa only [LinearMap.smul_apply, ModuleTower.map_hom_eq_transitionOfLE] using
        (isUniformlyAlmostProZero_cokernel_iff f).mp hcoker k n a ha)
    have hl (z : L) : l ((f.app (op (n + c k))).hom z) = φ.rangeRestrict ((g k * a) • z) := by
      apply Subtype.ext
      simp [l, φ, -ModuleTower.map_hom_eq_transitionOfLE, ← ModuleCat.comp_apply, ← f.naturality]
    refine ⟨ModuleCat.ofHom (d ∘ₗ l), ?_, ?_⟩
    · ext z
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, hl]
      simpa [mul_smul, smul_comm b] using LinearMap.congr_fun hd' ((g k * a) • z)
    · ext z
      simpa [φ, l, mul_smul, smul_comm b] using
        congrArg Subtype.val (LinearMap.congr_fun hd (l z))
  · obtain ⟨s, hs, hs'⟩ := hx
    obtain ⟨t, ht, ht'⟩ := hy
    exact ⟨s + t, by rw [Preadditive.comp_add, hs, ht, mul_add, add_smul],
      by rw [Preadditive.add_comp, hs', ht', mul_add, add_smul]⟩

/-- **Uniform annihilation under linear functors.** For a uniform almost-pro-isomorphism
`f` from a constant tower, both the kernel and the cokernel of the map obtained by applying
a linear functor `H` termwise are uniformly almost-pro-zero with the same constants.
No exactness assumption on `H` is needed. -/
theorem isUniformlyAlmostProZero_whiskerRight (hf : S.IsUniformAlmostProIso g c f)
    (H : ModuleCat.{v} V ⥤ ModuleCat.{w} V) [H.Linear V] :
    S.IsUniformlyAlmostProZero g c (kernel (Functor.whiskerRight f H)) ∧
      S.IsUniformlyAlmostProZero g c (cokernel (Functor.whiskerRight f H)) := by
  let α := Functor.whiskerRight f H
  simp only [isUniformlyAlmostProZero_iff_map, ← forall_and]
  intro k n ε hε
  obtain ⟨s, hs, hs'⟩ := hf.exists_scaledInverse k n hε
  let u := (homOfLE (Nat.le_add_right n (c k))).op
  have h₁ : α.app (op (n + c k)) ≫ H.map s =
      (g k * ε) • ((Functor.const ℕᵒᵖ).obj L ⋙ H).map u := by
    simpa [α, H.map_smul] using congrArg H.map hs
  have h₂ : H.map s ≫ α.app (op n) = (g k * ε) • (F ⋙ H).map u := by
    simpa [α, H.map_smul] using congrArg H.map hs'
  constructor
  · have hι : (kernel.ι α).app (op (n + c k)) ≫ α.app (op (n + c k)) = 0 := by
      simp [← NatTrans.comp_app]
    apply (cancel_mono ((kernel.ι α).app (op n))).mp
    simpa [reassoc_of% hι] using congrArg ((kernel.ι α).app (op (n + c k)) ≫ ·) h₁.symm
  · have hπ : α.app (op n) ≫ (cokernel.π α).app (op n) = 0 := by
      simp [← NatTrans.comp_app]
    apply (cancel_epi ((cokernel.π α).app (op (n + c k)))).mp
    simpa [hπ, -Functor.comp_map] using congrArg (· ≫ (cokernel.π α).app (op n)) h₂.symm

end TauCeti.Almost.BasicSetup.IsUniformAlmostProIso
