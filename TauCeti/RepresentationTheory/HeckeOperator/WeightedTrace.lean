/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Coinduced

/-!
# The weighted trace formula for twisted Hecke operators on equivariant functions

Let `A` be a field, `e : Γ →* G` a group homomorphism, `ρ` a representation of `Γ` on a
finite-dimensional `A`-vector space `W`, `K` a subgroup of `G` and `D` a subset of `G`. Let `M` be
an `A`-vector space identified, by an injective linear map `ι : M → (G → W)`, with the functions
`F : G → W` that are equivariant along `e` (`F (e γ * g) = ρ γ (F g)`, that is
`F ∈ Representation.coindV e ρ`), vanish on `D` and are right `K`-invariant.

Choose points `r i` of `G` and weights `w i` in `A`, finitely many, such that the finite sets
`S i g = {γ | g⁻¹ * e γ * r i ∈ K}` are empty for `g ∈ D` and satisfy `∑ i, w i * #(S i g) = 1`
for `g ∉ D`. Let `σ` be an automorphism of `G` preserving `K`, `s` an endomorphism of `W`, and
`f : G → A` right `K`-invariant and supported on finitely many cosets `g K`. For an endomorphism
`T` of `M` acting on functions by
`(T ψ) x = ∑_{q ∈ G ⧸ K} f q · s (ψ (σ⁻¹ (x q)))`,
the right translation by the Hecke function `f` (as in `Representation.heckeOperator`) after
`ψ ↦ s ∘ ψ ∘ σ⁻¹`, the space `M` is finite-dimensional and
`tr T = ∑ i, w i · ∑ᶠ γ, f ((r i)⁻¹ σ (e γ) σ (r i)) · tr (s ρ(γ))`.

For `v ∈ W` the function `g ↦ ∑ γ ∈ S i g, ρ γ v` lies in `M`, and the resulting linear maps
`J i : W → M` satisfy `∑ i, w i • J i (ψ (r i)) = ψ` for every `ψ ∈ M`.

## Main results

* `Representation.sum_apply_mem_coindV`: the function `g ↦ ∑ γ ∈ S g, ρ γ v` is equivariant.
* `Representation.exists_sum_smul_eq_self_of_sum_mul_card_eq_one`: the weighted maps through `W`
  add up to the identity of `M`.
* `Representation.finite_of_forall_notMem_exists_mul_mem`: `M` is finite-dimensional as soon as
  every `g ∉ D` lies in one of finitely many double cosets `e(Γ) * r i * K`.
* `Representation.trace_eq_sum_mul_finsum_mul_trace`: the weighted trace formula.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change and the advanced theory of the trace
  formula*, Annals of Math. Studies 120 (1989), ch. 1 §2.
* N. Dummigan, *A simple trace formula for algebraic modular forms*, Exp. Math. 22 (2013).

Ported from `New.trace_eq_weighted_sum` and its helpers in
`src/Lib/Shimura/TraceFormula/DefiniteTrace.lean` of the community Riemann hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descending from https://github.com/lsernau/grh-lean). Here the Hecke operator is given by a right
`K`-invariant function on `G` rather than by a group-ring element and its coset function, and the
target space is described by `Representation.coindV`.
-/

@[expose] public section

open Function Finset LinearMap

namespace Representation

variable {A G Γ W : Type*} [Field A] [Group G] [Group Γ] [AddCommGroup W] [Module A W]
  {e : Γ →* G} {ρ : Representation A Γ W} {K : Subgroup G}

/-- Let `S g` be finite sets of elements of `Γ` with `γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K`. Then for
every `v ∈ W` the function `g ↦ ∑ γ ∈ S g, ρ γ v` is equivariant along `e`. -/
theorem sum_apply_mem_coindV (r : G) (S : G → Finset Γ)
    (h_mem_S : ∀ (g : G) (γ : Γ), γ ∈ S g ↔ g⁻¹ * (e γ * r) ∈ K) (v : W) :
    (fun g ↦ ∑ γ ∈ S g, ρ γ v) ∈ coindV e ρ := by
  intro γ g
  rw [map_sum]
  -- left multiplication by `γ⁻¹` matches `S (e γ * g)` with `S g`
  refine Finset.sum_equiv (.mulLeft γ⁻¹) (fun δ ↦ ?_) (fun δ _ ↦ ?_)
  · rw [Equiv.coe_mulLeft, h_mem_S, h_mem_S, map_mul, map_inv, mul_inv_rev, mul_assoc,
      mul_assoc]
  · rw [Equiv.coe_mulLeft, map_mul, mul_apply_eq_comp, self_inv_apply]

variable {D : Set G} {M I : Type*} [AddCommGroup M] [Module A M]

/-- Let `ι` identify `M` with the `F : G → W` that are equivariant along `e`, zero on `D` and right
`K`-invariant, let `γ ∈ S i g` exactly when `g⁻¹ * (e γ * r i) ∈ K`, let `S i g` be empty for `g`
in `D`, and let `∑ i, w i * #(S i g) = 1` for `g` off `D`. Then there are linear maps
`J i : W → M` with `ι (J i v) g = ∑ γ ∈ S i g, ρ γ v`, and `∑ i, w i • J i (ι ψ (r i)) = ψ` for
every `ψ ∈ M`. -/
theorem exists_sum_smul_eq_self_of_sum_mul_card_eq_one [Fintype I] (ι : M →ₗ[A] G → W)
    (hι_injective : Injective ι)
    (hι_range : ∀ F : G → W, F ∈ range ι ↔
      F ∈ coindV e ρ ∧ (∀ g ∈ D, F g = 0) ∧ ∀ g, ∀ k ∈ K, F (g * k) = F g)
    (r : I → G) (w : I → A) (S : I → G → Finset Γ)
    (h_mem_S : ∀ (i : I) (g : G) (γ : Γ), γ ∈ S i g ↔ g⁻¹ * (e γ * r i) ∈ K)
    (h_empty : ∀ g ∈ D, ∀ i : I, S i g = ∅)
    (h_count : ∀ g ∉ D, ∑ i : I, w i * #(S i g) = 1) :
    ∃ J : I → W →ₗ[A] M, (∀ (i : I) (v : W) (g : G), ι (J i v) g = ∑ γ ∈ S i g, ρ γ v) ∧
      ∀ ψ : M, ∑ i, w i • J i (ι ψ (r i)) = ψ := by
  classical
  have mem_range (i : I) (v : W) : pi (fun g ↦ ∑ γ ∈ S i g, ρ γ) v ∈ range ι := by
    refine (hι_range _).2 ⟨?_, fun g hg ↦ ?_, fun g k hk ↦ ?_⟩
    · convert sum_apply_mem_coindV (ρ := ρ) (r i) (S i) (h_mem_S i) v using 1
      ext g
      rw [pi_apply, LinearMap.sum_apply]
    · rw [pi_apply, h_empty g hg i, Finset.sum_empty, LinearMap.zero_apply]
    · -- `S i` is constant on left cosets of `K`
      have h_S : S i (g * k) = S i g := by
        ext γ
        rw [h_mem_S, h_mem_S, mul_inv_rev, mul_assoc, mul_mem_cancel_left (inv_mem hk)]
      rw [pi_apply, pi_apply, h_S]
  let J (i : I) : W →ₗ[A] M :=
    codRestrictOfInjective (pi fun g ↦ ∑ γ ∈ S i g, ρ γ) ι hι_injective (mem_range i)
  have ι_J (i : I) (v : W) (g : G) : ι (J i v) g = ∑ γ ∈ S i g, ρ γ v := by simp [J]
  refine ⟨J, ι_J, fun ψ ↦ hι_injective (funext fun g ↦ ?_)⟩
  obtain ⟨equivariant, vanishes, invariant⟩ := (hι_range (ι ψ)).1 (mem_range_self ι ψ)
  -- Each `γ ∈ S i g` contributes `ρ γ (ι ψ (r i)) = ι ψ (e γ * r i) = ι ψ g`.
  have h_apply (i : I) (γ : Γ) (hγ : γ ∈ S i g) : ρ γ (ι ψ (r i)) = ι ψ g := by
    rw [← equivariant, ← invariant g _ ((h_mem_S i g γ).1 hγ), mul_inv_cancel_left]
  calc
    ι (∑ i, w i • J i (ι ψ (r i))) g = (∑ i, w i * #(S i g)) • ι ψ g := by
      rw [map_sum, Finset.sum_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Pi.smul_apply, ι_J, Finset.sum_congr rfl fun γ hγ ↦ h_apply i γ hγ,
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul A, smul_smul]
    _ = ι ψ g := by
      by_cases hg : g ∈ D
      · rw [vanishes g hg, smul_zero]
      · rw [h_count g hg, one_smul]

/-- Let `ι : M → (G → W)` be injective, with every `ι ψ` equivariant along `e`, zero on `D` and
right `K`-invariant, and let `W` be finite-dimensional. If every `g ∉ D` lies in one of finitely
many double cosets `e(Γ) * r i * K`, then `M` is finite-dimensional. -/
theorem finite_of_forall_notMem_exists_mul_mem [Finite I] [Module.Finite A W]
    (ι : M →ₗ[A] G → W) (hι_injective : Injective ι)
    (hι : ∀ ψ : M,
      ι ψ ∈ coindV e ρ ∧ (∀ g ∈ D, ι ψ g = 0) ∧ ∀ g, ∀ k ∈ K, ι ψ (g * k) = ι ψ g)
    (r : I → G) (hr : ∀ g ∉ D, ∃ (i : I) (γ : Γ), g⁻¹ * (e γ * r i) ∈ K) :
    Module.Finite A M := by
  -- `ψ` is determined by its values at the points `r i`
  refine .of_injective (LinearMap.pi fun i ↦ proj (r i) ∘ₗ ι)
    ((injective_iff_map_eq_zero _).2 fun ψ hψ ↦ hι_injective (funext fun g ↦ ?_))
  obtain ⟨equivariant, vanishes, invariant⟩ := hι ψ
  rw [map_zero, Pi.zero_apply]
  by_cases hg : g ∈ D
  · exact vanishes g hg
  obtain ⟨i, γ, hk⟩ := hr g hg
  have hψ_i : ι ψ (r i) = 0 := congrFun hψ i
  rw [← invariant g _ hk, mul_inv_cancel_left, equivariant, hψ_i, map_zero]

/-- **Weighted trace formula.** Let `ι` identify `M` with the `F : G → W` that are equivariant
along `e`, zero on `D` and right `K`-invariant, with `W` finite-dimensional. Let `r i` be points of
`G` and `w i` weights such that the sets `S i g = {γ | g⁻¹ * (e γ * r i) ∈ K}` are empty for
`g ∈ D` and `∑ i, w i * #(S i g) = 1` for `g ∉ D`. Let `σ` be an automorphism of `G` preserving
`K`, let `f : G → A` be right `K`-invariant and supported on finitely many cosets, and let `T`
send `ψ` to `x ↦ ∑_{q ∈ G ⧸ K} f q · s (ψ (σ⁻¹ (x q)))`. Then
`tr T = ∑ i, w i * ∑ᶠ γ, f ((r i)⁻¹ * σ (e γ) * σ (r i)) * tr (s * ρ γ)`. -/
theorem trace_eq_sum_mul_finsum_mul_trace [Fintype I] [Module.Finite A W] (ι : M →ₗ[A] G → W)
    (hι_injective : Injective ι)
    (hι_range : ∀ F : G → W, F ∈ range ι ↔
      F ∈ coindV e ρ ∧ (∀ g ∈ D, F g = 0) ∧ ∀ g, ∀ k ∈ K, F (g * k) = F g)
    (r : I → G) (w : I → A) (S : I → G → Finset Γ)
    (h_mem_S : ∀ (i : I) (g : G) (γ : Γ), γ ∈ S i g ↔ g⁻¹ * (e γ * r i) ∈ K)
    (h_empty : ∀ g ∈ D, ∀ i : I, S i g = ∅)
    (h_count : ∀ g ∉ D, ∑ i : I, w i * #(S i g) = 1)
    (σ : G ≃* G) (hσ : K.comap (σ : G →* G) = K) {s : Module.End A W} {f : G → A}
    (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g)
    (hf_fin : (support fun q : G ⧸ K ↦ f q.out).Finite) {T : Module.End A M}
    (hT : ∀ (ψ : M) (x : G),
      ι (T ψ) x = ∑ᶠ q : G ⧸ K, f q.out • s (ι ψ (σ.symm (x * q.out)))) :
    trace A M T =
      ∑ i : I, w i * ∑ᶠ γ : Γ, f ((r i)⁻¹ * σ (e γ) * σ (r i)) * trace A W (s * ρ γ) := by
  classical
  -- every `g ∉ D` lies in some `e(Γ) * r i * K`, as the weighted count there is `1`
  have hr (g : G) (hg : g ∉ D) : ∃ (i : I) (γ : Γ), g⁻¹ * (e γ * r i) ∈ K := by
    by_contra! h
    have h_S (i : I) : S i g = ∅ :=
      Finset.eq_empty_of_forall_notMem fun γ hγ ↦ h i γ ((h_mem_S i g γ).1 hγ)
    simpa [h_S] using h_count g hg
  have : Module.Finite A M := finite_of_forall_notMem_exists_mul_mem ι hι_injective
    (fun ψ ↦ (hι_range _).1 (mem_range_self ι ψ)) r hr
  obtain ⟨J, ι_J, sum_J⟩ := exists_sum_smul_eq_self_of_sum_mul_card_eq_one ι hι_injective
    hι_range r w S h_mem_S h_empty h_count
  have T_eq : T = ∑ i, w i • (T ∘ₗ J i ∘ₗ proj (r i) ∘ₗ ι) := by
    ext ψ
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, proj_apply,
      map_sum, map_smul] using congrArg T (sum_J ψ).symm
  rw [T_eq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  -- Moved over to `W`, the `i`-th term is `v ↦ ι (T (J i v)) (r i)`, which `hT` computes.
  let S' (q : G ⧸ K) : Finset Γ := S i (σ.symm (r i * q.out))
  have on_W : (proj (r i) ∘ₗ ι) ∘ₗ T ∘ₗ J i =
      ∑ q ∈ hf_fin.toFinset, ∑ γ ∈ S' q, f q.out • (s * ρ γ) := by
    ext v
    simp only [LinearMap.comp_apply, proj_apply]
    rw [hT, finsum_eq_sum_of_support_subset _ fun q hq ↦
      hf_fin.mem_toFinset.2 (left_ne_zero_of_smul hq)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, mul_apply_eq_comp, ι_J, map_sum,
      Finset.smul_sum, S']
  -- `γ` occurs in `S' q` exactly for one coset `q`, as `σ` preserves `K`.
  have mem_S' (γ : Γ) (q : G ⧸ K) : γ ∈ S' q ↔ q = ((r i)⁻¹ * σ (e γ) * σ (r i) : G) := by
    have h_σ (x : G) : σ x ∈ K ↔ x ∈ K := by simpa using SetLike.ext_iff.mp hσ x
    conv_rhs => rw [← q.out_eq, QuotientGroup.eq]
    rw [h_mem_S, ← h_σ, map_mul, map_inv, σ.apply_symm_apply, map_mul, mul_inv_rev]
    simp only [mul_assoc]
  -- the value of `f` at a coset representative is the value at any element of the coset
  have hf_out (x : G) : f (x : G ⧸ K).out = f x := by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
    rw [hk, hf x k k.property]
  calc
    trace A M ((T ∘ₗ J i) ∘ₗ proj (r i) ∘ₗ ι) = trace A W ((proj (r i) ∘ₗ ι) ∘ₗ T ∘ₗ J i) :=
      trace_comp_comm' _ _
    _ = ∑ x ∈ hf_fin.toFinset.sigma S', f x.1.out * trace A W (s * ρ x.2) := by
      simp only [on_W, map_sum, map_smul, smul_eq_mul, Finset.sum_sigma]
    _ = ∑ᶠ γ : Γ, f ((r i)⁻¹ * σ (e γ) * σ (r i)) * trace A W (s * ρ γ) := by
      -- group the pairs `(q, γ)` by `γ`
      rw [← finsum_sum_filter (·.2)]
      refine finsum_congr fun γ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_sigma]
      simp only [Finset.sum_ite_eq', mem_S', hf_out]
      refine ite_eq_left_iff.2 fun h ↦ ?_
      -- off the support of `f` both sides vanish
      rw [show f ((r i)⁻¹ * σ (e γ) * σ (r i)) = 0 by simpa [hf_out] using h, zero_mul]

end Representation
