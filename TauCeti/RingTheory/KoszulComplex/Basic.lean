/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Module.Torsion.PrimaryComponent
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The Koszul complex of a linear functional

For a linear functional `φ : M → R` on a module over a commutative ring, the Koszul complex
`K(φ)` is the chain complex `⋯ → ⋀³ M → ⋀² M → M → R` with `K(φ)ₙ = ⋀ⁿ M` and differential the
contraction by `φ`,
`d(v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1) ^ i φ(vᵢ) v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ`.
For a finite sequence `x = (x₁, …, xₙ)` in `R`, the functional `v ↦ ∑ᵢ vᵢ xᵢ` on `Rⁿ` gives the
Koszul complex `K(x)` of the sequence, whose zeroth homology is `R ⧸ (x₁, …, xₙ)`.

## Main declarations

* `TauCeti.koszulComplex φ`: the Koszul complex of `φ`, as an `ℕ`-indexed chain complex of
  `R`-modules.
* `TauCeti.koszulDifferential φ n`: its differential `⋀ⁿ⁺¹ M → ⋀ⁿ M`, the contraction by `φ`, with
  the alternating-deletion formula `TauCeti.koszulDifferential_ιMulti`, and
  `TauCeti.koszulDifferentialₗ`, the differential as a bilinear map in `φ` and the exterior vector.
* `TauCeti.zeroEquiv_koszulDifferential_zero`: under `⋀⁰ M ≅ R` and `⋀¹ M ≅ M`, the first
  differential is `φ` itself.
* `TauCeti.exact_koszulDifferential_of_retract`: exactness of a Koszul complex passes to a
  retract along linear maps compatible with the functionals.
* `TauCeti.exact_koszulDifferential_of_subsingleton`: the Koszul complex on the zero module is
  exact in positive degrees.
* `TauCeti.exact_koszulDifferential_of_surjective`: the Koszul complex of a surjective functional
  is exact in positive degrees.
* `TauCeti.map_fst_koszulDifferential_coprod`: the coordinate formula for the differential
  after adjoining one scalar to a linear functional.
* `TauCeti.wedgeLeft_comp_add_map_inl_comp`: the splitting `z = a + e ∧ b` of
  `⋀ⁿ⁺¹ (M × R)` into `a ∈ ⋀ⁿ⁺¹ M` and `b ∈ ⋀ⁿ M`, with `e = (0, 1)`, together with the
  component identities `TauCeti.map_fst_koszulDifferential_snd_comp_wedgeLeft` and
  `TauCeti.map_fst_koszulDifferential_snd_comp_map_inl`. The pure exterior-power component
  identities are in `TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic`.
* `TauCeti.koszulComplex.exactAt_succ_iff`: `Hₖ₊₁(K(φ)) = 0` exactly when the Koszul
  differentials out of and into `⋀ᵏ⁺¹ M` are exact.
* `TauCeti.koszulComplex.map`: the chain map `K(φ) → K(ψ)` induced by a linear map `g` with
  `ψ ∘ g = φ`, functorial in `g`.
* `TauCeti.koszulComplex.mapIso`: the isomorphism induced by a linear equivalence.
* `TauCeti.koszulComplex.smulHomotopy`: for `m : M`, exterior multiplication by `m` is a
  null-homotopy of multiplication by `φ(m)`, so that `φ(m)` annihilates the Koszul homology
  (`TauCeti.koszulComplex.smul_homology_eq_zero`).
* `TauCeti.koszulComplex.homologyZeroEquiv`: `H₀(K(φ)) ≃ R ⧸ φ(M)`, and its specialization
  `TauCeti.koszulComplex.homologyZeroEquivSpan` to `H₀(K(x)) ≃ R ⧸ (x₁, …, xₙ)` for a finite
  sequence. Both identifications carry induced maps to quotient maps by
  `TauCeti.koszulComplex.homologyZeroEquiv_homologyMap_map` and
  `TauCeti.koszulComplex.homologyZeroEquivSpan_homologyMap_map`.

## References

* [The Stacks Project, Tags 0622, 0623 and 0624](https://stacks.math.columbia.edu/tag/0621)
* [The Stacks Project, Tag 0626](https://stacks.math.columbia.edu/tag/0626) (Lemma 15.29.5,
  `f = de + ed` for `f = φ(e)`), for `TauCeti.koszulComplex.smulHomotopy`, and
  [Tag 0663](https://stacks.math.columbia.edu/tag/0663) (Lemma 15.29.6, multiplication by `fᵢ` is
  null-homotopic, so `(f₁, …, fᵣ)` annihilates the Koszul homology), for
  `TauCeti.koszulComplex.smul_homology_eq_zero`

The interface (the Koszul complex of a linear functional with exterior-power terms, the
alternating-deletion differential, `koszulComplex.map` along `ψ ∘ g = φ`, and the homotopy
`d(m ∧ v) + m ∧ d(v) = φ(m) v`) follows the design of Nailin Guan in the Mathlib pull requests
[mathlib4#43708](https://github.com/leanprover-community/mathlib4/pull/43708) (definition
of the Koszul complex) and
[mathlib4#43706](https://github.com/leanprover-community/mathlib4/pull/43706) (homotopy of the
Koszul complex). No code from those pull requests is vendored here.
-/

public section

noncomputable section

universe u v

open CategoryTheory CliffordAlgebra

namespace TauCeti

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

section Differential

variable (φ : Module.Dual R M)

/-- The Koszul differential `⋀ⁿ⁺¹ M → ⋀ⁿ M` of a linear functional `φ`: the contraction by `φ`,
`v₀ ∧ ⋯ ∧ vₙ ↦ ∑ᵢ (-1) ^ i φ(vᵢ) v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ` (see `koszulDifferential_ιMulti`). -/
def koszulDifferential (n : ℕ) : ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M :=
  (contractLeft (Q := (0 : QuadraticForm R M)) φ).restrict fun _ hx ↦
    ExteriorAlgebra.contractLeft_mem_exteriorPower φ hx

/-- The Koszul differential is the contraction by `φ`. -/
@[simp]
theorem coe_koszulDifferential_apply (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    (koszulDifferential φ n x : ExteriorAlgebra R M) =
      contractLeft (Q := (0 : QuadraticForm R M)) φ x :=
  (rfl)

/-- The Koszul differential on a wedge product of vectors is the alternating sum of deletions:
`d(v₀ ∧ ⋯ ∧ vₙ) = ∑ᵢ (-1) ^ i φ(vᵢ) v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₙ`. -/
theorem koszulDifferential_ιMulti (n : ℕ) (v : Fin (n + 1) → M) :
    koszulDifferential φ n (exteriorPower.ιMulti R (n + 1) v) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ) * φ (v i)) •
        exteriorPower.ιMulti R n (i.removeNth v) := by
  ext
  simp only [coe_koszulDifferential_apply, exteriorPower.ιMulti_apply_coe,
    ExteriorAlgebra.contractLeft_ιMulti, Submodule.coe_sum, Submodule.coe_smul]

/-- The Koszul differential squares to zero. -/
@[simp]
theorem koszulDifferential_comp_koszulDifferential (n : ℕ) :
    koszulDifferential φ n ∘ₗ koszulDifferential φ (n + 1) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext (contractLeft_contractLeft φ x.val)

/-- The Koszul differential squares to zero, elementwise. -/
@[simp]
theorem koszulDifferential_koszulDifferential (n : ℕ) (x : ⋀[R]^(n + 2) M) :
    koszulDifferential φ n (koszulDifferential φ (n + 1) x) = 0 :=
  LinearMap.congr_fun (koszulDifferential_comp_koszulDifferential φ n) x

variable (R M) in
/-- The Koszul differential `(φ, v) ↦ d_φ v` as a bilinear map, linear in the functional `φ` as
well as in `v`. -/
def koszulDifferentialₗ (n : ℕ) : Module.Dual R M →ₗ[R] ⋀[R]^(n + 1) M →ₗ[R] ⋀[R]^n M where
  toFun ψ := koszulDifferential ψ n
  map_add' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext <| by simp

@[simp]
theorem koszulDifferentialₗ_apply (n : ℕ) : koszulDifferentialₗ R M n φ = koszulDifferential φ n :=
  (rfl)

/-- The Koszul differential of `-φ` is the negative of that of `φ`. -/
@[simp]
theorem koszulDifferential_neg (n : ℕ) :
    koszulDifferential (-φ) n = -koszulDifferential φ n :=
  map_neg (koszulDifferentialₗ R M n) φ

/-- **The first Koszul differential is `φ`**: under the identifications `⋀⁰ M ≅ R` and
`⋀¹ M ≅ M`, the differential `⋀¹ M → ⋀⁰ M` is `φ`. -/
theorem zeroEquiv_comp_koszulDifferential_zero :
    (exteriorPower.zeroEquiv R M).toLinearMap ∘ₗ koszulDifferential φ 0 =
      φ ∘ₗ (exteriorPower.oneEquiv R M).toLinearMap := by
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
  simp [koszulDifferential_ιMulti]

/-- **The first Koszul differential is `φ`**, elementwise. -/
@[simp]
theorem zeroEquiv_koszulDifferential_zero (x : ⋀[R]^1 M) :
    exteriorPower.zeroEquiv R M (koszulDifferential φ 0 x) = φ (exteriorPower.oneEquiv R M x) :=
  LinearMap.congr_fun (zeroEquiv_comp_koszulDifferential_zero φ) x

/-- The first Koszul differential sends a vector, viewed in `⋀¹ M`, to its value under `φ`,
viewed in `⋀⁰ M`. -/
@[simp]
theorem koszulDifferential_zero_oneEquiv_symm (m : M) :
    koszulDifferential φ 0 ((exteriorPower.oneEquiv R M).symm m) =
      φ m • (exteriorPower.zeroEquiv R M).symm 1 := by
  apply (exteriorPower.zeroEquiv R M).injective
  simp

/-- In degree two, the Koszul differential sends `u ∧ v` to `φ(u) v - φ(v) u`. -/
@[simp]
theorem oneEquiv_koszulDifferential_one (v : Fin 2 → M) :
    exteriorPower.oneEquiv R M (koszulDifferential φ 1 (exteriorPower.ιMulti R 2 v)) =
      φ (v 0) • v 1 - φ (v 1) • v 0 := by
  simp [koszulDifferential_ιMulti, Fin.sum_univ_two, Fin.removeNth_apply,
    Fin.tail, sub_eq_add_neg]

/-- The image of the first Koszul differential, transported along `⋀⁰ M ≅ R`, is the image
of `φ`. -/
theorem map_zeroEquiv_range_koszulDifferential_zero :
    (LinearMap.range (koszulDifferential φ 0)).map (exteriorPower.zeroEquiv R M).toLinearMap =
      LinearMap.range φ := by
  rw [← LinearMap.range_comp, zeroEquiv_comp_koszulDifferential_zero,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- The Koszul differential is natural: if `ψ ∘ g = φ`, then `⋀ g` intertwines the Koszul
differentials of `φ` and `ψ`. -/
theorem koszulDifferential_comp_map {N : Type*} [AddCommGroup N] [Module R N]
    {ψ : Module.Dual R N} {g : M →ₗ[R] N} (h : ψ ∘ₗ g = φ) (n : ℕ) :
    koszulDifferential ψ n ∘ₗ exteriorPower.map (n + 1) g =
      exteriorPower.map n g ∘ₗ koszulDifferential φ n :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [ExteriorAlgebra.contractLeft_map, h]

/-- The Koszul differential is natural, elementwise: `⋀ g` carries the Koszul differential of
`ψ ∘ g` to that of `ψ`. -/
@[simp]
theorem koszulDifferential_map {N : Type*} [AddCommGroup N] [Module R N]
    (ψ : Module.Dual R N) (g : M →ₗ[R] N) (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    koszulDifferential ψ n (exteriorPower.map (n + 1) g x) =
      exteriorPower.map n g (koszulDifferential (ψ ∘ₗ g) n x) :=
  LinearMap.congr_fun (koszulDifferential_comp_map _ rfl n) x

/-- The `⋀ M`-component of the Koszul differential of the functional `(m, r) ↦ φ m + r x` on
`M × R` (the Koszul complex `K(φ, x)` of `φ` with `x` adjoined). Write `e = (0, 1)` and
`z = a + e ∧ b` with `a ∈ ⋀ᵏ⁺¹ M` and `b ∈ ⋀ᵏ M` embedded along `inl`; then `⋀ fst z = a` and
`⋀ fst (d_snd z) = b`, where `d_snd` is the Koszul differential of `snd`. Applying `⋀ fst` to the
differential of `z` gives `d a + x b`, which is the right-hand side below. -/
theorem map_fst_koszulDifferential_coprod (x : R) (k : ℕ) (z : ⋀[R]^(k + 1) (M × R)) :
    exteriorPower.map k (LinearMap.fst R M R)
        (koszulDifferential (φ.coprod (LinearMap.toSpanSingleton R R x)) k z) =
      koszulDifferential φ k (exteriorPower.map (k + 1) (LinearMap.fst R M R) z) +
        x • exteriorPower.map k (LinearMap.fst R M R)
          (koszulDifferential (LinearMap.snd R M R) k z) :=
  Subtype.ext <| by
    simp only [exteriorPower.coe_map, coe_koszulDifferential_apply, Submodule.coe_add,
      Submodule.coe_smul, ExteriorAlgebra.map_fst_contractLeft_coprod]

/-- The `b`-component `⋀ fst (d_snd z)` of `z = e ∧ b` in `⋀ⁿ⁺¹ (M × R)` is `b`, for
`e = (0, 1)` and `b ∈ ⋀ⁿ M`. -/
theorem map_fst_koszulDifferential_snd_comp_wedgeLeft (n : ℕ) :
    (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) n) ∘ₗ
        (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) n ∘ₗ
          exteriorPower.map n (LinearMap.inl R M R)) = LinearMap.id :=
  LinearMap.ext fun b ↦ Subtype.ext <| by
    simpa [contractLeft_ι_mul, ExteriorAlgebra.contractLeft_map, LinearMap.snd_comp_inl] using
      ExteriorAlgebra.leftInverse_map_fst_map_inl (N := R) b.val

/-- The `b`-component `⋀ fst (d_snd a)` of `a ∈ ⋀ⁿ⁺¹ M ⊆ ⋀ⁿ⁺¹ (M × R)` is zero. -/
theorem map_fst_koszulDifferential_snd_comp_map_inl (n : ℕ) :
    (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ koszulDifferential (LinearMap.snd R M R) n) ∘ₗ
        exteriorPower.map (n + 1) (LinearMap.inl R M R) = 0 :=
  LinearMap.ext fun b ↦ Subtype.ext <| by
    simp [LinearMap.snd_comp_inl]

/-- **The splitting `z = a + e ∧ b`** in `⋀ⁿ⁺¹ (M × R)`, with `e = (0, 1)`, `a = ⋀ fst z` and
`b = ⋀ fst (d_snd z)`, where `d_snd` is the Koszul differential of `snd`. Together with
`exteriorPower.map_fst_comp_map_inl`, `exteriorPower.map_fst_comp_wedgeLeft`,
`map_fst_koszulDifferential_snd_comp_wedgeLeft` and
`map_fst_koszulDifferential_snd_comp_map_inl`, it identifies `⋀ⁿ⁺¹ (M × R)` with
`⋀ⁿ⁺¹ M ⊕ ⋀ⁿ M`. -/
theorem wedgeLeft_comp_add_map_inl_comp (n : ℕ) :
    (ExteriorAlgebra.wedgeLeft (LinearMap.inr R M R 1) n ∘ₗ
          exteriorPower.map n (LinearMap.inl R M R)) ∘ₗ
        (exteriorPower.map n (LinearMap.fst R M R) ∘ₗ
          koszulDifferential (LinearMap.snd R M R) n) +
      exteriorPower.map (n + 1) (LinearMap.inl R M R) ∘ₗ
        exteriorPower.map (n + 1) (LinearMap.fst R M R) = LinearMap.id :=
  LinearMap.ext fun z ↦ Subtype.ext <| by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.coe_add,
      ExteriorAlgebra.coe_wedgeLeft_apply, exteriorPower.coe_map, coe_koszulDifferential_apply]
    rw [add_comm]
    exact ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd z.val

variable {φ} in
/-- **Exactness passes to retracts.** If `g : M → N` has a retraction `h` and `ψ = φ ∘ h` (so
that also `φ = ψ ∘ g`), then the Koszul complex `K(φ)` is a retract of `K(ψ)`, and exactness of
`K(ψ)` at `⋀ⁿ⁺¹ N` implies exactness of `K(φ)` at `⋀ⁿ⁺¹ M`. -/
theorem exact_koszulDifferential_of_retract {N : Type*} [AddCommGroup N] [Module R N]
    {ψ : Module.Dual R N} (g : M →ₗ[R] N) (h : N →ₗ[R] M) (hhg : h ∘ₗ g = LinearMap.id)
    (hψ : φ ∘ₗ h = ψ) (n : ℕ)
    (hex : Function.Exact (koszulDifferential ψ (n + 1)) (koszulDifferential ψ n)) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  have hφ : ψ ∘ₗ g = φ := by rw [← hψ, LinearMap.comp_assoc, hhg, LinearMap.comp_id]
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential φ n) fun z hz ↦ ?_
  obtain ⟨y, hy⟩ := (hex (exteriorPower.map (n + 1) g z)).1 (by
    rw [koszulDifferential_map, hφ, hz, map_zero])
  refine ⟨exteriorPower.map (n + 2) h y, ?_⟩
  rw [koszulDifferential_map, hψ, hy]
  simp only [← LinearMap.comp_apply, ← exteriorPower.map_comp, hhg,
    exteriorPower.map_id, LinearMap.id_apply]

variable {φ} in
/-- The Koszul complex of a functional on the zero module is exact in positive degrees, since the
exterior powers `⋀ⁿ⁺¹ M` vanish. -/
theorem exact_koszulDifferential_of_subsingleton [Subsingleton M] (n : ℕ) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  intro z
  obtain rfl : z = 0 := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact (Module.subsingleton R _).elim z 0
    · exact exteriorPower.eq_zero_of_finrank_lt _
        (by rw [Module.finrank_zero_of_subsingleton]; omega) z
  exact ⟨fun _ ↦ ⟨0, map_zero _⟩, fun _ ↦ map_zero _⟩

/-- The Koszul homotopy identity in degree zero: `d(m ∧ r) = φ(m) r` for `r ∈ ⋀⁰ M`. -/
theorem koszulDifferential_comp_wedgeLeft_zero (m : M) :
    koszulDifferential φ 0 ∘ₗ ExteriorAlgebra.wedgeLeft m 0 = φ m • LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by
    simp [contractLeft_ι_mul, ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ
        x.property]

/-- The Koszul homotopy identity in positive degrees: `m ∧ d(v) + d(m ∧ v) = φ(m) v`. -/
theorem wedgeLeft_comp_koszulDifferential_add (m : M) (n : ℕ) :
    ExteriorAlgebra.wedgeLeft m n ∘ₗ koszulDifferential φ n +
        koszulDifferential φ (n + 1) ∘ₗ ExteriorAlgebra.wedgeLeft m (n + 1) =
      φ m • LinearMap.id :=
  LinearMap.ext fun x ↦ Subtype.ext <| by simp [contractLeft_ι_mul]

variable {φ} in
/-- The Koszul complex of a surjective functional is exact in positive degrees: if `φ(m) = 1`, then
exterior multiplication by `m` is a contracting homotopy. No condition on `M` is needed. -/
theorem exact_koszulDifferential_of_surjective (hφ : Function.Surjective φ) (n : ℕ) :
    Function.Exact (koszulDifferential φ (n + 1)) (koszulDifferential φ n) := by
  obtain ⟨m, hm⟩ := hφ 1
  refine LinearMap.exact_of_comp_of_mem_range
    (koszulDifferential_comp_koszulDifferential φ n) fun z hz ↦
      ⟨ExteriorAlgebra.wedgeLeft m (n + 1) z, ?_⟩
  simpa [hz, hm] using LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add φ m n) z

end Differential

/-- The **Koszul complex** `K(φ)` of a linear functional `φ : M → R`: the `ℕ`-indexed chain complex
with `K(φ)ₙ = ⋀ⁿ M` and differential `koszulDifferential φ`, the contraction by `φ`.

The body is exposed so that the terms of the complex are definitionally the exterior powers, and
elements of `(koszulComplex φ).X n` can be used as elements of `⋀ⁿ M`. -/
@[expose] def koszulComplex (φ : Module.Dual R M) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (⋀[R]^n M))
    (fun n ↦ ModuleCat.ofHom (koszulDifferential φ n))
    fun n ↦ ModuleCat.hom_ext (koszulDifferential_comp_koszulDifferential φ n)

section

variable (φ : Module.Dual R M)

/-- The terms of the Koszul complex are the exterior powers. -/
@[simp]
theorem koszulComplex_X (n : ℕ) : (koszulComplex φ).X n = ModuleCat.of R (⋀[R]^n M) :=
  (rfl)

/-- The differential of the Koszul complex is the Koszul differential. -/
theorem koszulComplex_d (n : ℕ) :
    (koszulComplex φ).d (n + 1) n = ModuleCat.ofHom (koszulDifferential φ n) := by
  simp [koszulComplex]

/-- The differential of the Koszul complex is the Koszul differential, elementwise. -/
@[simp]
theorem koszulComplex_d_apply (n : ℕ) (x : ⋀[R]^(n + 1) M) :
    ((koszulComplex φ).d (n + 1) n).hom x = koszulDifferential φ n x :=
  congr($(koszulComplex_d φ n).hom x)

end

namespace koszulComplex

/-- The Koszul complex of a functional on `Rᵐ`, for instance that of `m` elements of `R`, vanishes
above degree `m`. -/
theorem isZero_X_of_lt {m n : ℕ} (φ : Module.Dual R (Fin m → R)) (hn : m < n) :
    Limits.IsZero ((koszulComplex φ).X n) := by
  have : Subsingleton (⋀[R]^n (Fin m → R)) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (Pi.basisFun R (Fin m))
      (Pi.basisFun R (Fin m)).span_eq n (by simpa using hn)
  rw [koszulComplex_X]
  exact ModuleCat.isZero_of_subsingleton _

variable (φ : Module.Dual R M)

/-- The Koszul complex `K(φ)` is exact at `⋀ᵏ⁺¹ M`, i.e. `Hₖ₊₁(K(φ)) = 0`, exactly when the
Koszul differentials `⋀ᵏ⁺² M → ⋀ᵏ⁺¹ M → ⋀ᵏ M` are exact. -/
theorem exactAt_succ_iff (k : ℕ) :
    (koszulComplex φ).ExactAt (k + 1) ↔
      Function.Exact (koszulDifferential φ (k + 1)) (koszulDifferential φ k) := by
  rw [HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g, koszulComplex_d]
  -- `ModuleCat.Hom.hom (ModuleCat.ofHom f)` is `f`; `ModuleCat.hom_ofHom` does not rewrite here
  -- because the terms of `koszulComplex φ` are only definitionally the exterior powers.
  rfl

section Map

variable {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {φ} {ψ : Module.Dual R N} {χ : Module.Dual R P}

/-- The chain map `K(φ) → K(ψ)` induced by a linear map `g : M → N` with `ψ ∘ g = φ`: in degree
`n` it is `⋀ⁿ g`. -/
def map (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) : koszulComplex φ ⟶ koszulComplex ψ :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (exteriorPower.map n g)) fun n ↦ by
    rw [koszulComplex_d, koszulComplex_d]
    exact ModuleCat.hom_ext (koszulDifferential_comp_map _ h n)

/-- In degree `n`, the chain map induced by `g` is `⋀ⁿ g`. -/
@[simp]
theorem map_f (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) (n : ℕ) :
    (map g h).f n = ModuleCat.ofHom (exteriorPower.map n g) := by
  rfl

/-- In degree `n`, the chain map induced by `g` is `⋀ⁿ g`, elementwise. -/
theorem map_f_hom_apply (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) (n : ℕ) (x : ⋀[R]^n M) :
    ((map g h).f n).hom x = exteriorPower.map n g x := by
  rw [map_f]
  -- `ModuleCat.hom_ofHom` does not rewrite here because the terms of `koszulComplex φ` are only
  -- definitionally the exterior powers.
  rfl

/-- A linear endomorphism intertwining two forms induces the identity in degree zero. -/
@[simp↓]
theorem map_f_zero {ψ : Module.Dual R M} (g : M →ₗ[R] M) (h : ψ ∘ₗ g = φ) :
    (map g h).f 0 = 𝟙 (ModuleCat.of R (⋀[R]^0 M)) := by
  rw [map_f]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  exact (exteriorPower.zeroEquiv R M).injective
    (LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality g) z)

/-- The identity of `M` induces the identity of `K(φ)`. -/
@[simp]
theorem map_id : map (φ := φ) LinearMap.id (LinearMap.comp_id φ) = 𝟙 (koszulComplex φ) := by
  ext n : 1
  rw [map_f, exteriorPower.map_id, HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- The chain map induced by a composite is the composite of the induced chain maps. -/
@[reassoc]
theorem map_comp (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ) (g' : N →ₗ[R] P) (h' : χ ∘ₗ g' = ψ) :
    map (g' ∘ₗ g) (by rw [← LinearMap.comp_assoc, h', h]) = map g h ≫ map g' h' := by
  ext n : 1
  rw [map_f, HomologicalComplex.comp_f, map_f, map_f, exteriorPower.map_comp]
  exact ModuleCat.ofHom_comp _ _

/-- The isomorphism `K(φ) ≅ K(ψ)` induced by a linear equivalence `e : M ≃ N` with `ψ ∘ e = φ`;
in degree `n` it is `⋀ⁿ e`. -/
def mapIso (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    koszulComplex φ ≅ koszulComplex ψ where
  hom := map e.toLinearMap h
  inv := map e.symm.toLinearMap (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id])
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exact e.symm_comp
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exact e.comp_symm

/-- The isomorphism induced by a linear equivalence `e` is the chain map induced by `e`. -/
@[simp]
theorem mapIso_hom (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    (mapIso e h).hom = map e.toLinearMap h :=
  (rfl)

/-- The inverse of the isomorphism induced by `e` is the chain map induced by `e.symm`. -/
@[simp]
theorem mapIso_inv (e : M ≃ₗ[R] N) (h : ψ ∘ₗ e.toLinearMap = φ) :
    (mapIso e h).inv =
      map e.symm.toLinearMap (by rw [← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) :=
  (rfl)

end Map

section Homotopy

/-- **Koszul homotopy**: for `m : M`, exterior multiplication `v ↦ m ∧ v` is a null-homotopy of
multiplication by `φ(m)` on `K(φ)`; see `koszulDifferential_comp_wedgeLeft_zero` and
`wedgeLeft_comp_koszulDifferential_add`. -/
def smulHomotopy (m : M) : Homotopy (φ m • 𝟙 (koszulComplex φ)) 0 :=
  Homotopy.mkChainComplex _ (fun n ↦ ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n))
    (ModuleCat.hom_ext (koszulDifferential_comp_wedgeLeft_zero φ m).symm)
    fun n ↦ by
      rw [koszulComplex_d, koszulComplex_d]
      exact ModuleCat.hom_ext (wedgeLeft_comp_koszulDifferential_add φ m n).symm

/-- The components of the Koszul homotopy are exterior multiplication by `m`. -/
@[simp]
theorem smulHomotopy_hom (m : M) (n : ℕ) :
    (smulHomotopy φ m).hom n (n + 1) = ModuleCat.ofHom (ExteriorAlgebra.wedgeLeft m n) :=
  Homotopy.mkChainComplex_hom_succ _ _ _ _ n

/-- **Every value of `φ` annihilates the Koszul homology**: `φ(m) • z = 0` for every class `z` in
every homology module of `K(φ)`. -/
theorem smul_homology_eq_zero (m : M) (n : ℕ) (z : (koszulComplex φ).homology n) :
    φ m • z = 0 := by
  have h := (smulHomotopy φ m).homologyMap_eq n
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at h
  simpa using congr(($h).hom z)

/-- The image ideal of the functional annihilates Koszul homology. -/
theorem range_le_annihilator_homology (n : ℕ) :
    LinearMap.range φ ≤ Module.annihilator R ((koszulComplex φ).homology n) := by
  rintro _ ⟨m, rfl⟩
  exact Module.mem_annihilator.mpr (smul_homology_eq_zero φ m n)

/-- Koszul homology is power torsion for the image ideal of the functional. -/
@[simp]
theorem primaryComponent_homology_eq_top (n : ℕ) :
    Ideal.primaryComponent ((koszulComplex φ).homology n) (LinearMap.range φ) = ⊤ :=
  Ideal.primaryComponent_eq_top_of_le_annihilator _ (n := 1)
    ((pow_one _).trans_le (range_le_annihilator_homology φ n))

end Homotopy

section HomologyZero

/-- `H₀(K(φ))` is the cokernel of the first differential `⋀¹ M → ⋀⁰ M`. -/
private def homologyZeroIso :
    (koszulComplex φ).homology 0 ≅
      ModuleCat.of R (⋀[R]^0 M ⧸ LinearMap.range (koszulDifferential φ 0)) :=
  (koszulComplex φ).isoHomologyι₀ ≪≫
    (koszulComplex φ).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
      ((koszulComplex φ).sc' 1 0 0).moduleCatOpcyclesIso

private theorem pOpcycles_comp_homologyZeroIso_hom :
    (koszulComplex φ).pOpcycles 0 ≫ (koszulComplex φ).isoHomologyι₀.inv ≫
        (homologyZeroIso φ).hom =
      ModuleCat.ofHom (LinearMap.range (koszulDifferential φ 0)).mkQ := by
  have h := ((koszulComplex φ).pOpcycles_opcyclesIsoSc'_hom_assoc 1 0 0 (by simp) (by simp)
    ((koszulComplex φ).sc' 1 0 0).moduleCatOpcyclesIso.hom).trans
      ((koszulComplex φ).sc' 1 0 0).pOpcycles_comp_moduleCatOpcyclesIso_hom
  simp only [homologyZeroIso, Iso.trans_hom, Iso.inv_hom_id_assoc]
  -- The codomain of `homologyZeroIso` is that of `moduleCatOpcyclesIso` with `sc'` unfolded.
  exact h

/-- **Zeroth Koszul homology**: `H₀(K(φ)) ≃ R ⧸ φ(M)`. It is the cokernel of the first
differential, transported along `⋀⁰ M ≅ R`; see `homologyZeroEquiv_apply`. -/
def homologyZeroEquiv : (koszulComplex φ).homology 0 ≃ₗ[R] R ⧸ LinearMap.range φ :=
  (homologyZeroIso φ).toLinearEquiv ≪≫ₗ
    Submodule.Quotient.equiv _ _ (exteriorPower.zeroEquiv R M)
      (map_zeroEquiv_range_koszulDifferential_zero φ)

/-- `homologyZeroEquiv` sends the class of `x ∈ ⋀⁰ M` to the class of the corresponding scalar. -/
@[simp]
theorem homologyZeroEquiv_apply (x : ⋀[R]^0 M) :
    homologyZeroEquiv φ
        ((koszulComplex φ).isoHomologyι₀.inv.hom (((koszulComplex φ).pOpcycles 0).hom x)) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R M x) := by
  have hx : (homologyZeroIso φ).hom.hom
      ((koszulComplex φ).isoHomologyι₀.inv.hom (((koszulComplex φ).pOpcycles 0).hom x)) =
      (LinearMap.range (koszulDifferential φ 0)).mkQ x :=
    congr(($(pOpcycles_comp_homologyZeroIso_hom φ)).hom x)
  -- `simp` does not rewrite with `Iso.toLinearEquiv_apply` here, so expose `hx` by `rw` first.
  rw [homologyZeroEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, hx]
  simp

/-- Under the degree-zero identification, a map of Koszul complexes induces the quotient
map for the inclusion of the images of the two functionals. -/
@[simp]
theorem homologyZeroEquiv_homologyMap_map {N : Type v} [AddCommGroup N] [Module R N]
    {φ : Module.Dual R M} {ψ : Module.Dual R N} (g : M →ₗ[R] N) (h : ψ ∘ₗ g = φ)
    (z : (koszulComplex φ).homology 0) :
    homologyZeroEquiv ψ (HomologicalComplex.homologyMap (map g h) 0 z) =
      Ideal.Quotient.factor (show LinearMap.range φ ≤ LinearMap.range ψ by
        rw [← h]
        exact LinearMap.range_comp_le_range g ψ) (homologyZeroEquiv φ z) := by
  let K := koszulComplex φ
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv)).mp inferInstance z
  rw [← ModuleCat.comp_apply, Category.assoc,
    ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap, map_f]
  simp only [ConcreteCategory.comp_apply]
  -- The degree-zero chain objects reduce to the corresponding zeroth exterior powers.
  erw [homologyZeroEquiv_apply, homologyZeroEquiv_apply]
  exact congrArg (Ideal.Quotient.mk (LinearMap.range ψ)) (LinearMap.congr_fun
    (exteriorPower.zeroEquiv_naturality g) y)

/-- **Zeroth Koszul homology of a finite sequence**: for `x = (xᵢ)` in `R`, the Koszul complex of
the functional `v ↦ ∑ᵢ vᵢ xᵢ` has `H₀ ≃ R ⧸ (xᵢ)`. -/
def homologyZeroEquivSpan {ι : Type*} [Fintype ι] (x : ι → R) :
    (koszulComplex (Fintype.linearCombination R x)).homology 0 ≃ₗ[R]
      R ⧸ Ideal.span (Set.range x) :=
  homologyZeroEquiv _ ≪≫ₗ Submodule.quotEquivOfEq _ _ (Fintype.range_linearCombination R x)

/-- `homologyZeroEquivSpan` sends the class of `y ∈ ⋀⁰ Rⁿ` to the class of the corresponding
scalar modulo `(xᵢ)`. -/
@[simp]
theorem homologyZeroEquivSpan_apply {ι : Type*} [Fintype ι] (x : ι → R)
    (y : ⋀[R]^0 (ι → R)) :
    homologyZeroEquivSpan x
        ((koszulComplex (Fintype.linearCombination R x)).isoHomologyι₀.inv.hom
          (((koszulComplex (Fintype.linearCombination R x)).pOpcycles 0).hom y)) =
      Ideal.Quotient.mk _ (exteriorPower.zeroEquiv R (ι → R) y) := by
  simpa [homologyZeroEquivSpan] using Submodule.quotEquivOfEq_mk _ _
    (Fintype.range_linearCombination R x) (exteriorPower.zeroEquiv R (ι → R) y)

/-- A compatible map between finite families induces reduction modulo the target ideal. -/
@[simp]
theorem homologyZeroEquivSpan_homologyMap_map {ι κ : Type v} [Fintype ι] [Fintype κ]
    {x : ι → R} {y : κ → R} (g : (ι → R) →ₗ[R] (κ → R))
    (h : Fintype.linearCombination R y ∘ₗ g = Fintype.linearCombination R x)
    (z : (koszulComplex (Fintype.linearCombination R x)).homology 0) :
    homologyZeroEquivSpan y (HomologicalComplex.homologyMap (map g h) 0 z) =
      Ideal.Quotient.factor (show Ideal.span (Set.range x) ≤ Ideal.span (Set.range y) by
        simp only [← Ideal.submodule_span_eq]
        rw [← Fintype.range_linearCombination R x, ← Fintype.range_linearCombination R y, ← h]
        exact LinearMap.range_comp_le_range g _) (homologyZeroEquivSpan x z) := by
  simp only [homologyZeroEquivSpan, LinearEquiv.trans_apply, homologyZeroEquiv_homologyMap_map]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (homologyZeroEquiv (Fintype.linearCombination R x) z)
  rw [← ha, Ideal.Quotient.factor_mk]
  -- Both quotient transports act on representatives by sending the class of a to itself.
  rfl

end HomologyZero

end koszulComplex

end TauCeti
