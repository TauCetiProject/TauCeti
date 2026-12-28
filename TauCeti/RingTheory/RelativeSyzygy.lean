/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Relative syzygies

Let `S` be an algebra over a commutative ring `R` and `N` an `S`-module. The *relative syzygy* of
`N` is the kernel of the action map `S ⊗[R] N → N`, `s ⊗ n ↦ s n`. It is the first syzygy of `N` in
the relative bar resolution, and it depends functorially both on `N` and on `S`.

This file studies how relative syzygies change along a surjection `S → B` whose kernel is a
`B`-module `M`, that is, along a square-zero extension of `B` by `M`. Write `W` and `Z` for the
relative syzygies over `S` and over `B` of a `B`-module `N`. If `B` is flat over `R`, there is a
short exact sequence of `B`-modules

`0 → M ⊗[B] N → B ⊗[S] W → Z → 0`,

in which `m ⊗ n` goes to the class of `m ⊗ n ∈ S ⊗[R] N`. Spliced with `0 → Z → B ⊗[R] N → N → 0`,
it gives a functorial two-extension of `N` by `M ⊗[B] N`. Flatness is needed for injectivity on the
left: for `R = ℤ`, `S = ℤ/4`, `B = ℤ/2` and `N = ℤ/2` the module `W` is zero, but `M ⊗[B] N` is not.

## Main definitions

* `TauCeti.relativeSyzygy R S N`: the kernel of `S ⊗[R] N → N`.
* `TauCeti.relativeSyzygyMap`: functoriality in `N`.
* `TauCeti.relativeSyzygyScalarMap`: functoriality in `S`, for `S → B`.
* `TauCeti.relativeSyzygyBaseChange`: the induced map `B ⊗[S] W → Z`.
* `TauCeti.kerTensorToRelativeSyzygy`: the map `M ⊗[B] N → B ⊗[S] W`.
* `TauCeti.relativeSyzygyTransition`: functoriality of `B ⊗[S] W` in the algebra `S` over `B`.

## Main results

* `TauCeti.relativeSyzygyMap_injective`, `TauCeti.relativeSyzygyMap_exact`,
  `TauCeti.relativeSyzygyMap_surjective`: relative syzygies are right exact in `N`, and exact if `S`
  is flat over `R`.
* `TauCeti.kerTensorToRelativeSyzygy_injective`, `TauCeti.kerTensorToRelativeSyzygy_exact`,
  `TauCeti.relativeSyzygyBaseChange_surjective`: exactness of the sequence above.

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. 260 (1980), Section 1: the degree-two operators
  attached to a surjection of rings.
-/

public section

open TensorProduct Function

namespace TauCeti

section Defs

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (N : Type*) [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

/-- The relative syzygy of an `S`-module `N` over `R`: the kernel of the action map
`S ⊗[R] N → N`, `s ⊗ n ↦ s • n`. -/
def relativeSyzygy : Submodule S (S ⊗[R] N) :=
  LinearMap.ker ((LinearMap.id : N →ₗ[R] N).liftBaseChange S)

variable {R S N}

theorem mem_relativeSyzygy {x : S ⊗[R] N} :
    x ∈ relativeSyzygy R S N ↔ (LinearMap.id : N →ₗ[R] N).liftBaseChange S x = 0 :=
  LinearMap.mem_ker

variable (R S N) in
/-- The relative syzygy is the kernel of the action map. -/
theorem exact_subtype_relativeSyzygy :
    Exact (relativeSyzygy R S N).subtype ((LinearMap.id : N →ₗ[R] N).liftBaseChange S) :=
  LinearMap.exact_subtype_ker_map _

@[simp]
theorem tmul_mem_relativeSyzygy {s : S} {n : N} : s ⊗ₜ n ∈ relativeSyzygy R S N ↔ s • n = 0 := by
  simp [mem_relativeSyzygy]

/-- Subtracting from `x` its image `n` in `N`, as `1 ⊗ n`, gives an element of the relative
syzygy. In particular `s ⊗ n - 1 ⊗ s n` lies in the relative syzygy. -/
theorem sub_one_tmul_mem_relativeSyzygy (x : S ⊗[R] N) :
    x - 1 ⊗ₜ (LinearMap.id : N →ₗ[R] N).liftBaseChange S x ∈ relativeSyzygy R S N := by
  simp [mem_relativeSyzygy]

/-- An element killed by `S → B` gives elements of the relative syzygy of every `B`-module. -/
theorem tmul_mem_relativeSyzygy_of_eq_zero {B : Type*} [CommRing B] [Algebra S B]
    [Module B N] [IsScalarTower S B N] {s : S} (hs : algebraMap S B s = 0) (n : N) :
    s ⊗ₜ n ∈ relativeSyzygy R S N := by
  rw [tmul_mem_relativeSyzygy, ← algebraMap_smul B, hs, zero_smul]

variable {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {N'' : Type*} [AddCommGroup N''] [Module R N''] [Module S N''] [IsScalarTower R S N'']

/-- The action map `S ⊗[R] N → N` is natural in the `S`-module `N`. -/
theorem liftBaseChange_id_baseChange (f : N →ₗ[S] N') (x : S ⊗[R] N) :
    (LinearMap.id : N' →ₗ[R] N').liftBaseChange S ((f.restrictScalars R).baseChange S x) =
      f ((LinearMap.id : N →ₗ[R] N).liftBaseChange S x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.liftBaseChange_comp, ← LinearMap.comp_apply,
    LinearMap.comp_liftBaseChange, LinearMap.id_comp, LinearMap.comp_id]

variable (R) in
/-- The map of relative syzygies induced by an `S`-linear map `f : N → N'`, the restriction of
`S ⊗ f`. -/
def relativeSyzygyMap (f : N →ₗ[S] N') : relativeSyzygy R S N →ₗ[S] relativeSyzygy R S N' :=
  ((f.restrictScalars R).baseChange S).restrict fun x hx ↦ by
    rw [mem_relativeSyzygy] at hx ⊢
    rw [liftBaseChange_id_baseChange, hx, map_zero]

@[simp]
theorem coe_relativeSyzygyMap (f : N →ₗ[S] N') (x : relativeSyzygy R S N) :
    (relativeSyzygyMap R f x : S ⊗[R] N') = (f.restrictScalars R).baseChange S x :=
  (rfl)

@[simp]
theorem relativeSyzygyMap_id :
    relativeSyzygyMap R (LinearMap.id : N →ₗ[S] N) = LinearMap.id := by
  ext x
  simp

theorem relativeSyzygyMap_comp (g : N' →ₗ[S] N'') (f : N →ₗ[S] N') :
    relativeSyzygyMap R (g ∘ₗ f) = relativeSyzygyMap R g ∘ₗ relativeSyzygyMap R f := by
  ext x
  simp [LinearMap.baseChange_comp]

@[simp]
theorem relativeSyzygyMap_add (f g : N →ₗ[S] N') :
    relativeSyzygyMap R (f + g) = relativeSyzygyMap R f + relativeSyzygyMap R g := by
  ext x
  simp [LinearMap.baseChange_add]

/-- For `S` flat over `R`, relative syzygies preserve injections. -/
theorem relativeSyzygyMap_injective [Module.Flat R S] {f : N →ₗ[S] N'} (hf : Injective f) :
    Injective (relativeSyzygyMap R f) := fun _ _ h ↦ Subtype.ext <|
  Module.Flat.lTensor_preserves_injective_linearMap (M := S) (f.restrictScalars R) hf
    congr(($h : S ⊗[R] N'))

/-- Subtracting `1 ⊗ n` from an element of `S ⊗[R] N` does not change its image under `S ⊗ f` if
`f n = 0`. -/
private theorem baseChange_sub_one_tmul {f : N →ₗ[S] N'} {x : S ⊗[R] N} {n : N} (hn : f n = 0) :
    (f.restrictScalars R).baseChange S (x - 1 ⊗ₜ n) = (f.restrictScalars R).baseChange S x := by
  rw [map_sub, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply, hn, tmul_zero, sub_zero]

/-- Relative syzygies preserve surjections. -/
theorem relativeSyzygyMap_surjective {f : N →ₗ[S] N'} (hf : Surjective f) :
    Surjective (relativeSyzygyMap R f) := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective S (g := f.restrictScalars R) hf y
  -- Correct the lift `x` of `y` by `1 ⊗ n`, where `n` is the image of `x` in `N`.
  have hn : f ((LinearMap.id : N →ₗ[R] N).liftBaseChange S x) = 0 := by
    rw [← liftBaseChange_id_baseChange]
    exact (congrArg _ hx).trans (mem_relativeSyzygy.1 y.property)
  exact ⟨⟨_, sub_one_tmul_mem_relativeSyzygy x⟩,
    Subtype.ext ((baseChange_sub_one_tmul hn).trans hx)⟩

/-- Relative syzygies preserve right exact sequences. -/
theorem relativeSyzygyMap_exact {f : N →ₗ[S] N'} {g : N' →ₗ[S] N''} (hfg : Exact f g)
    (hg : Surjective g) : Exact (relativeSyzygyMap R f) (relativeSyzygyMap R g) := by
  have h := lTensor_exact S (f := f.restrictScalars R) (g := g.restrictScalars R) hfg hg
  intro x
  rw [← Subtype.coe_inj, coe_relativeSyzygyMap, ZeroMemClass.coe_zero]
  refine (h (x : S ⊗[R] N')).trans ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    -- Correct `y` by `1 ⊗ n`, where `n` is the image of `y` in `N`; it goes to zero in `N'`.
    have hn : f ((LinearMap.id : N →ₗ[R] N).liftBaseChange S y) = 0 := by
      rw [← liftBaseChange_id_baseChange]
      exact (congrArg _ hy).trans (mem_relativeSyzygy.1 x.property)
    exact ⟨⟨_, sub_one_tmul_mem_relativeSyzygy y⟩,
      Subtype.ext ((baseChange_sub_one_tmul hn).trans hy)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

end Defs

section BaseChange

variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B]
  {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [Module B N] [IsScalarTower R S N]
  [IsScalarTower S B N]
  {M : Type*} [AddCommGroup M] [Module S M] [Module B M] [IsScalarTower S B M]
  (ι : M →ₗ[S] S) (hι : Exact ι (algebraMap S B)) (hB : Surjective (algebraMap S B))

omit [Module B M] [IsScalarTower S B M] in
include hι in
/-- In `B ⊗[S] W`, the class of `m ⊗ s n` is `s` times that of `m ⊗ n`: they differ by the class of
`m • (s ⊗ n - 1 ⊗ s n)`, and `m` acts as zero on `B`. -/
private theorem one_tmul_apply_tmul_smul (s : S) (m : M) (n : N) :
    (1 : B) ⊗ₜ[S] (⟨ι m ⊗ₜ (s • n), tmul_mem_relativeSyzygy_of_eq_zero
        (hι.apply_apply_eq_zero m) _⟩ : relativeSyzygy R S N) =
      s • (1 : B) ⊗ₜ[S] ⟨ι m ⊗ₜ n, tmul_mem_relativeSyzygy_of_eq_zero
        (hι.apply_apply_eq_zero m) n⟩ := by
  let d : relativeSyzygy R S N := ⟨_, sub_one_tmul_mem_relativeSyzygy (s ⊗ₜ n)⟩
  have h : (1 : B) ⊗ₜ[S] (ι m • d) = 0 := by
    rw [← smul_tmul, Algebra.smul_def, hι.apply_apply_eq_zero, zero_mul, zero_tmul]
  rw [← add_zero (_ ⊗ₜ _), ← h, ← tmul_add, ← tmul_smul]
  congr 1
  ext
  simp [d, smul_sub, smul_tmul', mul_comm]

variable (R N) in
/-- Let `M` be the kernel of a surjection `S → B`, and suppose that it is a `B`-module. For a
`B`-module `N`, this is the map `M ⊗[B] N → B ⊗[S] W`, `m ⊗ n ↦ 1 ⊗ (m ⊗ n)`, into the base change
of the relative syzygy `W` of `N` over `S`. -/
def kerTensorToRelativeSyzygy : M ⊗[B] N →ₗ[B] B ⊗[S] relativeSyzygy R S N :=
  TensorProduct.lift <| LinearMap.mk₂ B
    (fun m n ↦ 1 ⊗ₜ
      ⟨ι m ⊗ₜ n, tmul_mem_relativeSyzygy_of_eq_zero (hι.apply_apply_eq_zero m) n⟩)
    (fun m m' n ↦ by rw [← tmul_add]; congr 1; ext; simp [add_tmul])
    (fun b m n ↦ by
      obtain ⟨s, rfl⟩ := hB b
      simp only [algebraMap_smul]
      rw [← tmul_smul]; congr 1; ext
      simp [smul_tmul'])
    (fun m n n' ↦ by rw [← tmul_add]; congr 1; ext; simp [tmul_add])
    (fun b m n ↦ by
      obtain ⟨s, rfl⟩ := hB b
      simp only [algebraMap_smul]
      exact one_tmul_apply_tmul_smul ι hι s m n)

@[simp]
theorem kerTensorToRelativeSyzygy_tmul (m : M) (n : N) :
    kerTensorToRelativeSyzygy R N ι hι hB (m ⊗ₜ n) =
      1 ⊗ₜ ⟨ι m ⊗ₜ n,
        tmul_mem_relativeSyzygy_of_eq_zero (hι.apply_apply_eq_zero m) n⟩ :=
  (rfl)

/-- The maps `M ⊗[B] N → B ⊗[S] W` are natural in the `B`-module `N`. -/
theorem kerTensorToRelativeSyzygy_lTensor {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N']
    [Module B N'] [IsScalarTower R S N'] [IsScalarTower S B N'] (f : N →ₗ[B] N') (t : M ⊗[B] N) :
    kerTensorToRelativeSyzygy R N' ι hι hB (f.lTensor M t) =
      (relativeSyzygyMap R (f.restrictScalars S)).baseChange B
        (kerTensorToRelativeSyzygy R N ι hι hB t) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m n =>
    rw [LinearMap.lTensor_tmul, kerTensorToRelativeSyzygy_tmul, kerTensorToRelativeSyzygy_tmul,
      LinearMap.baseChange_tmul]
    congr 1

variable [Algebra R B] [IsScalarTower R S B] [IsScalarTower R B N]

/-- The action maps `S ⊗[R] N → N` and `B ⊗[R] N → N` are compatible. -/
theorem liftBaseChange_id_rTensor (x : S ⊗[R] N) :
    (LinearMap.id : N →ₗ[R] N).liftBaseChange B
        (AlgebraTensorModule.rTensor R N (Algebra.linearMap S B) x) =
      (LinearMap.id : N →ₗ[R] N).liftBaseChange S x := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s n => simp

variable (R S B N) in
/-- The map of relative syzygies of a `B`-module `N` induced by `S → B`, the restriction of
`S ⊗[R] N → B ⊗[R] N`. -/
def relativeSyzygyScalarMap : relativeSyzygy R S N →ₗ[S] relativeSyzygy R B N where
  toFun x := ⟨AlgebraTensorModule.rTensor R N (Algebra.linearMap S B) x, by
    rw [mem_relativeSyzygy, liftBaseChange_id_rTensor, mem_relativeSyzygy.1 x.property]⟩
  map_add' x y := by ext; simp
  map_smul' s x := by ext; simp

@[simp]
theorem coe_relativeSyzygyScalarMap (x : relativeSyzygy R S N) :
    (relativeSyzygyScalarMap R S B N x : B ⊗[R] N) =
      AlgebraTensorModule.rTensor R N (Algebra.linearMap S B) x :=
  (rfl)

variable (R S B N) in
/-- The `B`-linear map `B ⊗[S] W → Z` from the base change of the relative syzygy `W` of `N` over
`S` to the relative syzygy `Z` over `B`. -/
def relativeSyzygyBaseChange : B ⊗[S] relativeSyzygy R S N →ₗ[B] relativeSyzygy R B N :=
  (relativeSyzygyScalarMap R S B N).liftBaseChange B

@[simp]
theorem relativeSyzygyBaseChange_tmul (b : B) (x : relativeSyzygy R S N) :
    relativeSyzygyBaseChange R S B N (b ⊗ₜ x) = b • relativeSyzygyScalarMap R S B N x :=
  (rfl)

/-- The change of scalars on relative syzygies is natural in the `B`-module `N`. -/
theorem relativeSyzygyScalarMap_map {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N']
    [Module B N'] [IsScalarTower R S N'] [IsScalarTower S B N'] [IsScalarTower R B N']
    (f : N →ₗ[B] N') (x : relativeSyzygy R S N) :
    relativeSyzygyScalarMap R S B N' (relativeSyzygyMap R (f.restrictScalars S) x) =
      relativeSyzygyMap R f (relativeSyzygyScalarMap R S B N x) := by
  ext
  simp only [coe_relativeSyzygyScalarMap, coe_relativeSyzygyMap]
  generalize (x : S ⊗[R] N) = y
  induction y with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul s n => simp

/-- The maps `B ⊗[S] W → Z` are natural in the `B`-module `N`. -/
theorem relativeSyzygyBaseChange_map {N' : Type*} [AddCommGroup N'] [Module R N'] [Module S N']
    [Module B N'] [IsScalarTower R S N'] [IsScalarTower S B N'] [IsScalarTower R B N']
    (f : N →ₗ[B] N') (z : B ⊗[S] relativeSyzygy R S N) :
    relativeSyzygyBaseChange R S B N'
        ((relativeSyzygyMap R (f.restrictScalars S)).baseChange B z) =
      relativeSyzygyMap R f (relativeSyzygyBaseChange R S B N z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul b x =>
    rw [LinearMap.baseChange_tmul, relativeSyzygyBaseChange_tmul, relativeSyzygyBaseChange_tmul,
      map_smul, relativeSyzygyScalarMap_map]

/-- For `S → B` surjective, the map `B ⊗[S] W → Z` is surjective. -/
theorem relativeSyzygyBaseChange_surjective (hB : Surjective (algebraMap S B)) :
    Surjective (relativeSyzygyBaseChange R S B N) := by
  intro y
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective N
    (g := (Algebra.linearMap S B).restrictScalars R) hB y
  refine ⟨1 ⊗ₜ ⟨x, ?_⟩, Subtype.ext ?_⟩
  · rw [mem_relativeSyzygy, ← liftBaseChange_id_rTensor (B := B)]
    exact (congrArg _ hx).trans (mem_relativeSyzygy.1 y.property)
  · rw [relativeSyzygyBaseChange_tmul, one_smul]
    exact hx

omit [IsScalarTower R S B] in
/-- On the image of `t ∈ M ⊗[R] N`, the map `M ⊗[B] N → B ⊗[S] W` is `1 ⊗ x`, where `x` is the image
of `t` in `S ⊗[R] N`. -/
private theorem kerTensorToRelativeSyzygy_mapOfCompatibleSMul [Module R M] [IsScalarTower R S M]
    [IsScalarTower R B M] (t : M ⊗[R] N) :
    ∃ x : relativeSyzygy R S N, (x : S ⊗[R] N) = (ι.restrictScalars R).rTensor N t ∧
      kerTensorToRelativeSyzygy R N ι hι hB (mapOfCompatibleSMul B R B M N t) = 1 ⊗ₜ x := by
  induction t with
  | add t t' ht ht' =>
    obtain ⟨x, hx, hx'⟩ := ht
    obtain ⟨y, hy, hy'⟩ := ht'
    exact ⟨x + y, by simp [hx, hy], by rw [map_add, map_add, hx', hy', tmul_add]⟩
  | tmul m n =>
    exact ⟨⟨ι m ⊗ₜ n, tmul_mem_relativeSyzygy_of_eq_zero (hι.apply_apply_eq_zero m) n⟩, by simp,
      by simp⟩

/-- The sequence `M ⊗[B] N → B ⊗[S] W → Z` is exact. -/
theorem kerTensorToRelativeSyzygy_exact :
    Exact (kerTensorToRelativeSyzygy R N ι hι hB) (relativeSyzygyBaseChange R S B N) := by
  let := Module.restrictScalars R S M
  have : IsScalarTower R S M := .restrictScalars R S M
  have : IsScalarTower R B M := .to₁₃₄ R S B M
  have h := rTensor_exact N (f := ι.restrictScalars R)
    (g := (Algebra.linearMap S B).restrictScalars R) hι hB
  refine fun z ↦ ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective S _ B hB z
    obtain ⟨t, ht⟩ := (h x).1 <| by simpa using! congr(($hz : B ⊗[R] N))
    obtain ⟨y, hy, hy'⟩ :=
      kerTensorToRelativeSyzygy_mapOfCompatibleSMul (R := R) (N := N) ι hι hB t
    exact ⟨_, hy'.trans congr(1 ⊗ₜ $(Subtype.ext (hy.trans ht)))⟩
  · rintro ⟨t, rfl⟩
    induction t with
    | add t t' ht ht' => rw [map_add, map_add, ht, ht', add_zero]
    | tmul m n => ext; simp [hι.apply_apply_eq_zero]

omit [Module B M] [IsScalarTower S B M] [Module S N] [IsScalarTower R S N] in
/-- Under `M ⊗[S] (S ⊗[R] N) ≅ M ⊗[R] N → S ⊗[R] N`, an element `m ⊗ y` goes to `m • y`. -/
private theorem rTensor_cancelBaseChange_tmul [Module R M] [IsScalarTower R S M] (m : M)
    (y : S ⊗[R] N) :
    (ι.restrictScalars R).rTensor N (AlgebraTensorModule.cancelBaseChange R S S M N (m ⊗ₜ y)) =
      ι m • y := by
  induction y with
  | add y y' hy hy' => simp only [tmul_add, map_add, smul_add, hy, hy']
  | tmul s n => simp [smul_tmul', mul_comm]

omit [IsScalarTower R S B] in
/-- Under `M ⊗[S] (S ⊗[R] N) ≅ M ⊗[R] N → M ⊗[B] N`, an element `m ⊗ (s ⊗ n)` goes to `m ⊗ s n`. -/
private theorem mapOfCompatibleSMul_cancelBaseChange_tmul [Module R M] [IsScalarTower R S M]
    [IsScalarTower R B M] (m : M) (y : S ⊗[R] N) :
    mapOfCompatibleSMul B R B M N (AlgebraTensorModule.cancelBaseChange R S S M N (m ⊗ₜ y)) =
      m ⊗ₜ (LinearMap.id : N →ₗ[R] N).liftBaseChange S y := by
  induction y with
  | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
  | tmul s n =>
    rw [AlgebraTensorModule.cancelBaseChange_tmul, mapOfCompatibleSMul_tmul,
      LinearMap.liftBaseChange_tmul, LinearMap.id_apply, ← algebraMap_smul B s m,
      ← algebraMap_smul B s n, smul_tmul]

/-- If `B` is flat over `R`, then the map `M ⊗[B] N → B ⊗[S] W` is injective. -/
theorem kerTensorToRelativeSyzygy_injective [Module.Flat R B] (hinj : Injective ι) :
    Injective (kerTensorToRelativeSyzygy R N ι hι hB) := by
  let := Module.restrictScalars R S M
  have : IsScalarTower R S M := .restrictScalars R S M
  have : IsScalarTower R B M := .to₁₃₄ R S B M
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨t, rfl⟩ := mapOfCompatibleSMul_surjective B R B M N t
  obtain ⟨x, hx, hx'⟩ := kerTensorToRelativeSyzygy_mapOfCompatibleSMul (R := R) (N := N) ι hι hB t
  -- `x` vanishes in `B ⊗[S] W`, so it lies in `ι M • W`.
  have hx₀ : (1 : B) ⊗ₜ[S] x = 0 := hx'.symm.trans ht
  obtain ⟨z, hz⟩ := (rTensor_exact (relativeSyzygy R S N) (g := Algebra.linearMap S B) hι hB
    ((1 : S) ⊗ₜ x)).1 <| by simpa using hx₀
  -- `μ` lifts the multiplication `M ⊗[S] W → ι M • W` to `M ⊗[R] N`, and dies in `M ⊗[B] N`.
  let μ : M ⊗[S] relativeSyzygy R S N →ₗ[S] M ⊗[R] N :=
    (AlgebraTensorModule.cancelBaseChange R S S M N).toLinearMap ∘ₗ
      (relativeSyzygy R S N).subtype.lTensor M
  have hμ (z) : (ι.restrictScalars R).rTensor N (μ z) =
      (TensorProduct.lid S (relativeSyzygy R S N) (ι.rTensor _ z) : S ⊗[R] N) := by
    induction z with
    | add z z' hz hz' => simp only [map_add, hz, hz', Submodule.coe_add]
    | tmul m w => simpa [μ] using rTensor_cancelBaseChange_tmul ι m (w : S ⊗[R] N)
  have hμ' (z) : mapOfCompatibleSMul B R B M N (μ z) = 0 := by
    induction z with
    | add z z' hz hz' => simp only [map_add, hz, hz', add_zero]
    | tmul m w => simpa [μ, mem_relativeSyzygy.1 w.property] using
      mapOfCompatibleSMul_cancelBaseChange_tmul (B := B) m (w : S ⊗[R] N)
  have hflat : Injective ((ι.restrictScalars R).rTensor N) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact LinearMap.lTensor_injective_of_exact_of_flat
      ((Algebra.linearMap S B).restrictScalars R) hB _ hinj hι N
  rw [show t = μ z from hflat (by rw [hμ, hz, ← hx]; simp), hμ']

end BaseChange

section Transition

variable {R S S' B : Type*} [CommRing R] [CommRing S] [CommRing S'] [CommRing B] [Algebra R S]
  [Algebra R S'] [Algebra S S'] [Algebra S B] [Algebra S' B] [IsScalarTower R S S']
  [IsScalarTower S S' B]
  {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [Module S' N] [IsScalarTower R S N]
  [IsScalarTower R S' N] [IsScalarTower S S' N]

variable (R S S' B N) in
/-- The map `B ⊗[S] W → B ⊗[S'] W'` between the base changes to `B` of the relative syzygies of `N`
over `S` and over `S'` induced by a map `S → S'` of algebras over `B`. -/
def relativeSyzygyTransition : B ⊗[S] relativeSyzygy R S N →ₗ[B] B ⊗[S'] relativeSyzygy R S' N :=
  LinearMap.liftBaseChange B
    ((TensorProduct.mk S' B (relativeSyzygy R S' N) 1).restrictScalars S ∘ₗ
      relativeSyzygyScalarMap R S S' N)

@[simp]
theorem relativeSyzygyTransition_tmul (b : B) (x : relativeSyzygy R S N) :
    relativeSyzygyTransition R S S' B N (b ⊗ₜ x) = b ⊗ₜ relativeSyzygyScalarMap R S S' N x := by
  simp [relativeSyzygyTransition, smul_tmul']

variable [Module B N] [IsScalarTower S B N] [IsScalarTower S' B N]

/-- The maps `M ⊗[B] N → B ⊗[S] W` are natural in the algebra `S` over `B`, together with the
kernel `M` of `S → B`. -/
theorem relativeSyzygyTransition_kerTensorToRelativeSyzygy {M M' : Type*} [AddCommGroup M]
    [Module S M] [Module B M] [IsScalarTower S B M] [AddCommGroup M'] [Module S' M'] [Module B M']
    [IsScalarTower S' B M'] (ι : M →ₗ[S] S) (hι : Exact ι (algebraMap S B))
    (hB : Surjective (algebraMap S B)) (ι' : M' →ₗ[S'] S') (hι' : Exact ι' (algebraMap S' B))
    (hB' : Surjective (algebraMap S' B)) (φ : M →ₗ[B] M')
    (hφ : ∀ m, algebraMap S S' (ι m) = ι' (φ m)) (t : M ⊗[B] N) :
    relativeSyzygyTransition R S S' B N (kerTensorToRelativeSyzygy R N ι hι hB t) =
      kerTensorToRelativeSyzygy R N ι' hι' hB' (φ.rTensor N t) := by
  induction t with
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul m n =>
    simp only [kerTensorToRelativeSyzygy_tmul, relativeSyzygyTransition_tmul,
      LinearMap.rTensor_tmul]
    congr 1
    ext
    simp [hφ]

variable [Algebra R B] [IsScalarTower R S B] [IsScalarTower R S' B] [IsScalarTower R B N]

/-- The change of scalars on relative syzygies is transitive. -/
@[simp]
theorem relativeSyzygyScalarMap_scalarMap (x : relativeSyzygy R S N) :
    relativeSyzygyScalarMap R S' B N (relativeSyzygyScalarMap R S S' N x) =
      relativeSyzygyScalarMap R S B N x := by
  ext
  simp only [coe_relativeSyzygyScalarMap]
  generalize (x : S ⊗[R] N) = y
  induction y with
  | add y y' hy hy' => simp only [map_add, hy, hy']
  | tmul s n => simp [← IsScalarTower.algebraMap_apply]

/-- The maps `B ⊗[S] W → Z` to the relative syzygy over `B` are natural in the algebra `S`
over `B`. -/
theorem relativeSyzygyBaseChange_transition (z : B ⊗[S] relativeSyzygy R S N) :
    relativeSyzygyBaseChange R S' B N (relativeSyzygyTransition R S S' B N z) =
      relativeSyzygyBaseChange R S B N z := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul b x =>
    rw [relativeSyzygyTransition_tmul, relativeSyzygyBaseChange_tmul,
      relativeSyzygyBaseChange_tmul, relativeSyzygyScalarMap_scalarMap]

end Transition

end TauCeti
