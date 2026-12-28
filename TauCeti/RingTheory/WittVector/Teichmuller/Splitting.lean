/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.RingTheory.WittVector.Teichmuller.Coeff

import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# The Teichmüller splitting along a line

Let `S` be a perfect ring of characteristic `p`. Every vector `v` of `W(S)^ι` is congruent to
`[v₀] + p [v₁]` modulo `p²`, where `v₀` and `v₁` are its vectors of Teichmüller coordinates
(`WittVector.teichmullerCoeff`). The map `v ↦ v₀` is additive but `v ↦ v₁` is not: the coordinate in
position `1` of `[a] + [b]` need not vanish.

Let `K` be a submodule of `S^ι` and let `L ⊆ W(S)^ι` consist of the vectors with `v₀ ∈ K`
(`TauCeti.WittVector.coeffZeroPreimage`). If `K` is an invertible `S`-module, then for `a, b ∈ K`
the vector of the coordinates in position `1` of `[aᵢ] + [bᵢ]` lies in `K` again
(`TauCeti.WittVector.teichmuller_add_teichmuller_teichmullerCoeff_one_mem`), since locally `a` and
`b` are multiples of one vector. So `v ↦ (v₀, v₁ mod K)` is additive on `L`. It induces an
isomorphism `L ⧸ p L ≃ K × S^ι ⧸ K`, which is canonical and thus splits the extension
`0 → S^ι ⧸ K → L ⧸ p L → K → 0`.

The hypothesis on `K` is needed. For `p = 2`, the coordinate in position `1` of `[a] + [b]` is the
square root of `a b`. The vectors `(1, 0, 1)` and `(0, 1, 1)` span a submodule `K` of rank two of
`S³`, and their vector of these coordinates is `(0, 0, 1)`, which does not lie in `K`.

## Main definitions

* `TauCeti.WittVector.coeffZeroPreimage p K`: the vectors of `W(S)^ι` whose zeroth coordinates lie
  in `K`.
* `TauCeti.WittVector.teichmullerSplitting p K`: the map `v ↦ (v₀, v₁ mod K)`, for `K` invertible.

## Main results

* `TauCeti.WittVector.teichmullerSplitting_surjective`,
  `TauCeti.WittVector.ker_teichmullerSplitting`: the splitting is surjective with kernel `p L`.
-/

public section

namespace TauCeti.WittVector

open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {S ι : Type*} [CommRing S]

local notation "𝕎" => WittVector p

variable (p) in
/-- The vectors of `W(S)^ι` whose vector of zeroth coordinates lies in the submodule `K` of
`S^ι`. -/
noncomputable def coeffZeroPreimage (K : Submodule S (ι → S)) : Submodule (𝕎 S) (ι → 𝕎 S) :=
  K.comap (constantCoeff.toSemilinearMap.compLeftSemilinear ι)

/-- Membership in `coeffZeroPreimage p K` is membership of the zeroth coordinates in `K`. -/
@[simp]
theorem mem_coeffZeroPreimage {K : Submodule S (ι → S)} {v : ι → 𝕎 S} :
    v ∈ coeffZeroPreimage p K ↔ (fun i ↦ (v i).coeff 0) ∈ K := by
  have h : constantCoeff.toSemilinearMap.compLeftSemilinear ι v = fun i ↦ (v i).coeff 0 := by
    ext i
    simp
  rw [coeffZeroPreimage, Submodule.mem_comap, h]

variable [CharP S p] [PerfectRing S p] {K : Submodule S (ι → S)}

/-- **The carry of two vectors of a line lies in the line.** Let `K ⊆ S^ι` be an invertible module
and `x, y ∈ K`. The vector of the Teichmüller coordinates in position `1` of `[xᵢ] + [yᵢ]` lies
in `K`. -/
theorem teichmuller_add_teichmuller_teichmullerCoeff_one_mem [Module.Invertible S K]
    {x y : ι → S} (hx : x ∈ K) (hy : y ∈ K) :
    (fun i ↦ (teichmuller p (x i) + teichmuller p (y i)).teichmullerCoeff 1) ∈ K := by
  set c : ι → S := fun i ↦ (teichmuller p (x i) + teichmuller p (y i)).teichmullerCoeff 1
  -- For a functional `ξ` on `K` and `m ∈ K`, the multiple `ξ m • c` is a multiple of `m`.
  have key (ξ : Module.Dual S K) (m : K) : ξ m • c ∈ K := by
    have hmul (z : K) : ξ m • (z : ι → S) = ξ z • (m : ι → S) :=
      congrArg Subtype.val (Module.Invertible.apply_smul_comm ξ m z)
    have : ξ m • c = (teichmuller p (ξ ⟨x, hx⟩) +
        teichmuller p (ξ ⟨y, hy⟩)).teichmullerCoeff 1 • (m : ι → S) := by
      funext i
      have h₁ : ξ m * x i = ξ ⟨x, hx⟩ * m.val i := congrFun (hmul ⟨x, hx⟩) i
      have h₂ : ξ m * y i = ξ ⟨y, hy⟩ * m.val i := congrFun (hmul ⟨y, hy⟩) i
      calc ξ m * c i
        _ = (teichmuller p (ξ m) *
              (teichmuller p (x i) + teichmuller p (y i))).teichmullerCoeff 1 :=
            (teichmullerCoeff_teichmuller_mul ..).symm
        _ = (teichmuller p (m.val i) *
              (teichmuller p (ξ ⟨x, hx⟩) + teichmuller p (ξ ⟨y, hy⟩))).teichmullerCoeff 1 := by
            simp only [mul_add, ← map_mul, h₁, h₂, mul_comm (m.val i)]
        _ = m.val i * (teichmuller p (ξ ⟨x, hx⟩) +
              teichmuller p (ξ ⟨y, hy⟩)).teichmullerCoeff 1 := teichmullerCoeff_teichmuller_mul ..
        _ = _ := mul_comm ..
    exact this ▸ K.smul_mem _ m.property
  -- The values `ξ m` generate the unit ideal.
  obtain ⟨s, hs⟩ := Module.Invertible.exists_finset_sum_apply_eq_one (R := S) (M := K)
  rw [← one_smul S c, ← hs, Finset.sum_smul]
  exact K.sum_mem fun q _ ↦ key q.1 q.2

variable (p K) in
/-- **The Teichmüller splitting.** For an invertible submodule `K` of `S^ι`, the map
`v ↦ (v₀, v₁ mod K)` on the vectors `v ≡ [v₀] + p [v₁]` of `W(S)^ι` with `v₀ ∈ K`. -/
noncomputable def teichmullerSplitting [Module.Invertible S K] :
    coeffZeroPreimage p K →ₛₗ[(constantCoeff : 𝕎 S →+* S)] K × ((ι → S) ⧸ K) where
  toFun v := (⟨fun i ↦ (v.val i).coeff 0, mem_coeffZeroPreimage.mp v.property⟩,
    Submodule.Quotient.mk fun i ↦ (v.val i).teichmullerCoeff 1)
  map_add' v w := by
    refine Prod.ext (Subtype.ext <| funext fun i ↦ by simp [add_coeff_zero]) ?_
    rw [Prod.mk_add_mk, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    convert teichmuller_add_teichmuller_teichmullerCoeff_one_mem (p := p)
      (mem_coeffZeroPreimage.mp v.property) (mem_coeffZeroPreimage.mp w.property) using 1
    funext i
    simp only [Submodule.coe_add, Pi.add_apply, Pi.sub_apply]
    rw [add_teichmullerCoeff_one, add_sub_cancel_left]
  map_smul' a v := by
    refine Prod.ext (Subtype.ext <| funext fun i ↦ by simp [mul_coeff_zero]) ?_
    rw [Prod.smul_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    convert K.smul_mem (a.teichmullerCoeff 1) (mem_coeffZeroPreimage.mp v.property) using 1
    funext i
    simp [mul_teichmullerCoeff_one]

variable [Module.Invertible S K]

/-- The Teichmüller splitting in coordinates. -/
@[simp]
theorem teichmullerSplitting_apply (v : coeffZeroPreimage p K) :
    teichmullerSplitting p K v = (⟨fun i ↦ (v.val i).coeff 0, mem_coeffZeroPreimage.mp v.property⟩,
      Submodule.Quotient.mk fun i ↦ (v.val i).teichmullerCoeff 1) :=
  (rfl)

/-- The Teichmüller splitting is surjective: `([xᵢ] + p [uᵢ])ᵢ` goes to `(x, u mod K)`. -/
theorem teichmullerSplitting_surjective : Function.Surjective (teichmullerSplitting p K) := by
  rintro ⟨x, u⟩
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective K u
  have h (i : ι) : (teichmuller p (x.val i) + p * teichmuller p (u i)).coeff 0 = x.val i := by
    rw [add_coeff_zero, mul_coeff_zero, coeff_p_zero, zero_mul, add_zero, teichmuller_coeff_zero]
  refine ⟨⟨fun i ↦ teichmuller p (x.val i) + p * teichmuller p (u i), ?_⟩, ?_⟩
  · simp only [mem_coeffZeroPreimage, h, SetLike.coe_mem]
  · simp [h]

/-- The kernel of the Teichmüller splitting is `p` times its source. -/
theorem ker_teichmullerSplitting :
    LinearMap.ker (teichmullerSplitting p K) = Ideal.span {(p : 𝕎 S)} • ⊤ := by
  ext v
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hv
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.mp (LinearMap.mem_ker.mp hv)
    have h₀ (i : ι) : (v.val i).teichmullerCoeff 0 = 0 := by
      simpa using congrFun (congrArg Subtype.val h₀) i
    choose w hw hw' using fun i ↦ exists_eq_teichmuller_add_natCast_mul (v.val i)
    refine ⟨⟨w, ?_⟩, Submodule.mem_top, Subtype.ext <| funext fun i ↦ ?_⟩
    · simpa [← teichmullerCoeff_zero, hw'] using h₁
    · simpa [h₀] using (hw i).symm
  · rintro ⟨w, -, rfl⟩
    rw [LinearMap.mem_ker, map_smulₛₗ, map_natCast, CharP.cast_eq_zero, zero_smul]

end TauCeti.WittVector
