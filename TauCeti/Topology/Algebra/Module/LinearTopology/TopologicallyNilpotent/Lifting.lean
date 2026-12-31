/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.TopologicallyNilpotent
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Topology.Algebra.Module.LinearTopology.EquicontinuousSum
import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Lifting
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Basic

/-!
# Equivariant maps out of Tate modules with a topologically nilpotent endomorphism

Let `T` be a topologically nilpotent endomorphism of a Tate module `M` with a continuous left
inverse, and `S` one of a complete Hausdorff linearly topologized module `N` with a continuous right
inverse. The main case is that of topologically nilpotent automorphisms. We show that the equation
`S φ - φ T = ψ` has a solution `φ : M → N` for every continuous linear map `ψ : M → N`. It follows
that a continuous linear map `M → N'` commuting with automorphisms lifts along an equivariant open
surjection `N → N'` to a map commuting with the automorphisms, if `N` is first countable and `N'` is
Hausdorff: some lift exists because Tate modules are projective, and solving the equation corrects
it. In other words,
`M` is projective among modules with a topologically nilpotent automorphism too.

To solve the equation, write the identity of `M` as `a + b`, where `a` takes values in a lattice and
`b` has open kernel. The powers of `S` contract the image of a lattice under `ψ`, and the powers of
`T` move every element of `M` into the kernel of `b`. So the two series in

`φ = ∑_{n ≥ 0} S⁻ⁿ⁻¹ ψ b Tⁿ - ∑_{n ≥ 0} Sⁿ ψ a T⁻ⁿ⁻¹`

converge, and `S φ - φ T = ψ b + ψ a = ψ` since both telescope.

## Main results

* `TauCeti.IsTate.exists_apply_sub_apply_eq`: the equation `S φ - φ T = ψ` is solvable, with values
  in any closed invariant submodule which contains those of `ψ`.
* `TauCeti.IsTate.exists_comp_eq_of_semiconj`: equivariant lifts of equivariant maps.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  Theorem 3.10, where the automorphisms are the multiplications by `t` on modules over `R((t))`.
-/

public section

open ContinuousLinearMap Filter Topology

namespace TauCeti.IsTate

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [TopologicalSpace M]
  [IsTate R M] [AddCommGroup N] [Module R N] [UniformSpace N] [IsUniformAddGroup N]
  [IsLinearTopology R N] [CompleteSpace N] [T2Space N] {T T' : M →L[R] M} {S S' : N →L[R] N}

/-- The series `∑ Sⁿ g T'ⁿ⁺¹` converges to a continuous linear map if `S` is topologically nilpotent
and `g` takes values in a submodule which is finitely generated modulo every open submodule. -/
private theorem exists_hasSum_pow_apply_pow_succ (T' : M →L[R] M) (hS : S.IsTopologicallyNilpotent)
    {g : M →L[R] N} {K : Submodule R N}
    (hK : ∀ V : Submodule R N, IsOpen (V : Set N) → (K.map V.mkQ).FG) (hg : ∀ m, g m ∈ K) :
    ∃ φ : M →L[R] N, ∀ m, HasSum (fun n : ℕ ↦ (S ^ n) (g ((T' ^ (n + 1)) m))) (φ m) := by
  have := IsTate.isTopologicalAddGroup R M
  have hU (U : Submodule R N) (hU : IsOpen (U : Set N)) :
      ∀ᶠ n : ℕ in atTop, ∀ m, (S ^ n) (g m) ∈ U := by
    filter_upwards [hS.eventually_map_pow_le hK hU] with n hn m
    exact hn (Submodule.mem_map_of_mem (hg m))
  refine exists_continuousLinearMap_hasSum_of_tendsto_cofinite
    (fun n : ℕ ↦ (S ^ n) ∘L g ∘L (T' ^ (n + 1))) (fun m ↦ ?_) fun V hV ↦ ?_
  · rw [Nat.cofinite_eq_atTop]
    refine (IsLinearTopology.hasBasis_open_submodule R).tendsto_right_iff.mpr fun U hU' ↦ ?_
    filter_upwards [hU U hU'] with n hn using hn _
  · obtain ⟨U, hU', hUV⟩ := (IsLinearTopology.hasBasis_open_submodule R).mem_iff.mp hV
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hU U hU')
    -- The terms with `n < n₀` are finitely many continuous maps.
    have hfin : ∀ᶠ m in 𝓝 (0 : M), ∀ n ∈ Finset.range n₀, ((S ^ n) ∘L g ∘L (T' ^ (n + 1))) m ∈ U :=
      (Finset.eventually_all _).mpr fun n _ ↦
        (ContinuousLinearMap.continuous _).tendsto' 0 0 (map_zero _) (hU'.mem_nhds U.zero_mem)
    filter_upwards [hfin] with m hm n
    obtain hn | hn := lt_or_ge n n₀
    · exact hUV (hm n (Finset.mem_range.mpr hn))
    · exact hUV (hn₀ n hn _)

/-- The series `∑ S'ⁿ⁺¹ g Tⁿ` converges to a continuous linear map if `T` is topologically nilpotent
and the kernel of `g` is open. -/
private theorem exists_hasSum_pow_succ_apply_pow (S' : N →L[R] N) (hT : T.IsTopologicallyNilpotent)
    {g : M →L[R] N} (hg : IsOpen (g.ker : Set M)) :
    ∃ φ : M →L[R] N, ∀ m, HasSum (fun n : ℕ ↦ (S' ^ (n + 1)) (g ((T ^ n) m))) (φ m) := by
  have := IsTate.isTopologicalAddGroup R M
  have h0 {n : ℕ} {m : M} (h : (T ^ n) m ∈ g.ker) : ((S' ^ (n + 1)) ∘L g ∘L (T ^ n)) m = 0 := by
    have : g ((T ^ n) m) = 0 := by simpa using h
    simp [this]
  refine exists_continuousLinearMap_hasSum_of_tendsto_cofinite
    (fun n : ℕ ↦ (S' ^ (n + 1)) ∘L g ∘L (T ^ n)) (fun m ↦ ?_) fun V hV ↦ ?_
  · rw [Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hT.tendsto_pow_apply m).eventually (hg.mem_nhds g.ker.zero_mem)] with n hn
    exact (h0 hn).symm
  · filter_upwards [hT.eventually_forall_pow_apply_mem (hg.mem_nhds g.ker.zero_mem)] with m hm n
    exact h0 (hm n) ▸ mem_of_mem_nhds hV

/-- **Sylvester's equation for topologically nilpotent endomorphisms.** Let `T` be a topologically
nilpotent endomorphism of a Tate module `M` with a left inverse `T'`, and `S` a topologically
nilpotent endomorphism of a complete Hausdorff linearly topologized module `N` with a right inverse
`S'`. Then every continuous linear map `ψ : M → N` is of the form `S φ - φ T` for a continuous
linear map `φ`. If `ψ` takes values in a closed submodule `K` which is invariant under `S` and `S'`,
then `φ` can be chosen to do so too. -/
theorem exists_apply_sub_apply_eq (hT : T.IsTopologicallyNilpotent) (hT' : T' * T = 1)
    (hS : S.IsTopologicallyNilpotent) (hS' : S * S' = 1) {K : Submodule R N}
    (hK : IsClosed (K : Set N)) (hSK : ∀ x ∈ K, S x ∈ K) (hSK' : ∀ x ∈ K, S' x ∈ K)
    {ψ : M →L[R] N} (hψ : ∀ m, ψ m ∈ K) :
    ∃ φ : M →L[R] N, (∀ m, S (φ m) - φ (T m) = ψ m) ∧ ∀ m, φ m ∈ K := by
  have := IsTate.isTopologicalAddGroup R M
  obtain ⟨a, b, hab, ⟨L, hL, ha⟩, hb⟩ := IsTate.exists_add_eq_id R M
  obtain ⟨φ₁, h₁⟩ := exists_hasSum_pow_apply_pow_succ T' hS (g := ψ ∘L a)
    (fun V hV ↦ hL.fg_map_map_mkQ ψ hV) fun m ↦ Submodule.mem_map_of_mem (ha m)
  obtain ⟨φ₂, h₂⟩ := exists_hasSum_pow_succ_apply_pow S' hT (g := ψ ∘L b)
    (Submodule.isOpen_mono (LinearMap.ker_le_ker_comp _ _) hb)
  have hTT (m : M) : T' (T m) = m := by simpa using congr($hT' m)
  have hSS (x : N) : S (S' x) = x := by simpa using congr($hS' x)
  have hpow {A : N →L[R] N} (hA : ∀ x ∈ K, A x ∈ K) (n : ℕ) {x : N} (hx : x ∈ K) :
      (A ^ n) x ∈ K := by
    rw [FunLike.coe_pow_eq_iterate]
    exact Set.MapsTo.iterate hA n hx
  refine ⟨φ₂ - φ₁, fun m ↦ ?_, fun m ↦ K.sub_mem ?_ ?_⟩
  · -- Both series telescope.
    have e₁ : S (φ₁ m) = φ₁ (T m) - ψ (a m) := by
      have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (S ^ n) (ψ (a ((T' ^ n) m)))) 1).mpr
        (by simpa [pow_succ, hTT] using h₁ (T m))
      refine ((h₁ m).mapL S).unique ?_
      simpa [pow_succ'] using h
    have e₂ : φ₂ (T m) = S (φ₂ m) - ψ (b m) := by
      have h := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (S' ^ n) (ψ (b ((T ^ n) m)))) 1).mpr
        (by simpa [pow_succ', hSS] using (h₂ m).mapL S)
      refine (h₂ (T m)).unique ?_
      simpa [pow_succ] using h
    have : ψ m = ψ (a m) + ψ (b m) := by rw [← map_add, hab]
    simp only [sub_apply, map_sub, e₁, e₂, this]
    abel
  · exact HasSum.mem hK (fun _ ↦ hpow hSK' _ (hψ _)) (h₂ m)
  · exact HasSum.mem hK (fun _ ↦ hpow hSK _ (hψ _)) (h₁ m)

/-- **Equivariant lifting.** Let `T` be a topologically nilpotent endomorphism with a left inverse
of a Tate module `M`, and `S` a topologically nilpotent endomorphism with a right inverse of a
complete first countable Hausdorff linearly topologized module `N`. Let `π : N → N'` be a surjective
open continuous linear map to a Hausdorff module, which intertwines `S` with an injective
endomorphism `S₀` of `N'`. Then every continuous linear
map `f : M → N'` which intertwines `T` with `S₀` lifts to a continuous linear map `M → N` which
intertwines `T` with `S`. -/
theorem exists_comp_eq_of_semiconj [(𝓝 (0 : N)).IsCountablyGenerated] {N' : Type*} [AddCommGroup N']
    [Module R N'] [TopologicalSpace N'] [T2Space N'] (hT : T.IsTopologicallyNilpotent)
    (hT' : T' * T = 1) (hS : S.IsTopologicallyNilpotent) (hS' : S * S' = 1) {S₀ : N' →ₗ[R] N'}
    (hS₀ : Function.Injective S₀) {π : N →L[R] N'} (hπ : IsOpenMap π)
    (hs : Function.Surjective π) (hπS : Function.Semiconj π S S₀) {f : M →L[R] N'}
    (hf : Function.Semiconj f T S₀) :
    ∃ g : M →L[R] N, π ∘L g = f ∧ Function.Semiconj g T S := by
  obtain ⟨g, rfl⟩ := IsTate.exists_comp_eq hπ hs f
  have hSS (x : N) : S (S' x) = x := by simpa using congr($hS' x)
  -- The error `S g - g T` takes values in the kernel of `π`.
  obtain ⟨φ, hφ, hφπ⟩ := exists_apply_sub_apply_eq hT hT' hS hS' (K := π.ker) π.isClosed_ker
    (fun x hx ↦ by simp_all [hπS.eq])
    (fun x hx ↦ hS₀ (by simpa [← hπS.eq, hSS] using hx)) (ψ := S ∘L g - g ∘L T) fun m ↦ by
      simpa [hπS.eq, sub_eq_zero] using (hf.eq m).symm
  refine ⟨g - φ, ?_, fun m ↦ ?_⟩
  · ext m
    simpa using hφπ m
  · have := hφ m
    simp only [sub_apply, comp_apply, map_sub] at this ⊢
    grind

end TauCeti.IsTate
