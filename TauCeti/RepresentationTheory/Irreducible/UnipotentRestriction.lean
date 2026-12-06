/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Nilpotent.GeomSum

/-!
# Irreducibility on a normal subgroup through a unipotent element

Let `ρ` be a representation of a group `G` over a field `k`, let `N` be a subgroup of `G`, and let
`g ∈ G` act by a unipotent operator `ρ g`, with a power `g ^ n` in `N` for some `n` invertible in
`k`. Then `ρ (g ^ n) = ρ g ^ n` is unipotent, so it fixes every line it preserves, and its fixed
vectors are those of `ρ g` (`TauCeti.pow_smul_eq_self_iff`). Hence `ρ g` fixes every `N`-stable
line.

If `V` is two-dimensional and `ρ g ≠ 1`, the fixed space of `ρ g` is a line, so it is the only
`N`-stable line. When `N` is normal, `G` permutes the `N`-stable lines, so this line would be
`G`-stable. Therefore a two-dimensional irreducible representation stays irreducible on `N`.

This is how irreducibility of a two-dimensional residual Galois representation survives
restriction to the absolute Galois group of a quadratic field: there `n = 2`, because every square
lies in that index-two normal subgroup, the residue characteristic is odd, and `g` is an inertia
element at a prime where the residual representation is ramified, acting by a nontrivial unipotent
operator.

Each hypothesis on `g` is needed. In characteristic two the transvection `!![1, 1; 0, 1]` has
square `1`, so its square lies in every subgroup and gives no information. The irreducible
two-dimensional representation of `S₃` in characteristic `5` becomes reducible on the normal
subgroup `A₃` after adjoining cube roots of unity; there the transpositions, whose squares lie in
`A₃`, act with eigenvalues `1` and `-1` rather than unipotently.

## Main results

* `Subrepresentation.toSubmodule_le_ker_sub_one_of_finrank_eq_one`: `ρ g` fixes every `N`-stable
  line.
* `Subrepresentation.toSubmodule_eq_ker_sub_one_of_finrank_eq_one`: in dimension two, with
  `ρ g ≠ 1`, every `N`-stable line is the fixed line of `ρ g`.
* `Representation.IsIrreducible.comp_subtype_of_isNilpotent_sub_one`: in dimension two, an
  irreducible representation stays irreducible on a normal subgroup `N`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191 (2020),
  329–354, Lemma 2.8.1.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {N : Subgroup G} {g : G} {n : ℕ}

/-- If `ρ g` is unipotent and `g ^ n` lies in `N` for some `n` invertible in `k`, then `ρ g` fixes
every vector of a line stable under `N`. -/
theorem _root_.Subrepresentation.toSubmodule_le_ker_sub_one_of_finrank_eq_one
    (W : Subrepresentation (ρ.comp N.subtype)) (hW : finrank k W.toSubmodule = 1)
    (hg : IsNilpotent (ρ g - 1)) (hgn : g ^ n ∈ N) (hn : (n : k) ≠ 0) :
    W.toSubmodule ≤ LinearMap.ker (ρ g - 1) := by
  obtain ⟨⟨w, hwW⟩, hw0, hspan⟩ := finrank_eq_one_iff'.mp hW
  have hw0' : w ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  -- The line is spanned by `w`, which is an eigenvector of the unipotent operator `ρ (g ^ n)`.
  obtain ⟨c, hc⟩ := hspan ⟨_, W.apply_mem_toSubmodule ⟨g ^ n, hgn⟩ hwW⟩
  have hc : (ρ (g ^ n) - 1) w = (c - 1) • w := by
    simpa [sub_smul] using congrArg (· - w) (congrArg Subtype.val hc).symm
  have hc1 : c = 1 := by
    have heig : End.HasEigenvalue (ρ (g ^ n) - 1) (c - 1) :=
      End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr hc, hw0'⟩
    rw [map_pow] at heig
    exact sub_eq_zero.mp (heig.isNilpotent_of_isNilpotent
      (TauCeti.isNilpotent_pow_sub_one hg n)).eq_zero
  -- Fixed vectors of `ρ g ^ n` are fixed by `ρ g`, since `n` is invertible.
  have hn' : IsUnit (n : End k V) := by
    simpa using (Ne.isUnit hn).map (algebraMap k (End k V))
  have hfix : ρ g w = w := by
    have := (TauCeti.pow_smul_eq_self_iff hg hn' w).mp
    simp only [End.smul_def] at this
    exact this (by simpa [hc1, sub_eq_zero, map_pow] using hc)
  intro v hv
  obtain ⟨a, ha⟩ := hspan ⟨v, hv⟩
  have hv' : v = a • w := (congrArg Subtype.val ha).symm
  simp [hv', hfix]

/-- In dimension two, if `ρ g ≠ 1` is unipotent and `g ^ n` lies in `N` for some `n` invertible in
`k`, then every line stable under `N` is the fixed line of `ρ g`. In particular there is at most one
such line. -/
theorem _root_.Subrepresentation.toSubmodule_eq_ker_sub_one_of_finrank_eq_one
    (hV : finrank k V = 2) (W : Subrepresentation (ρ.comp N.subtype))
    (hW : finrank k W.toSubmodule = 1) (hg : IsNilpotent (ρ g - 1)) (hg1 : ρ g ≠ 1)
    (hgn : g ^ n ∈ N) (hn : (n : k) ≠ 0) :
    W.toSubmodule = LinearMap.ker (ρ g - 1) := by
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  refine Submodule.eq_of_le_of_finrank_le
    (W.toSubmodule_le_ker_sub_one_of_finrank_eq_one hW hg hgn hn) ?_
  have hlt : finrank k (LinearMap.ker (ρ g - 1)) < 2 := hV ▸ Submodule.finrank_lt
    fun h ↦ hg1 (sub_eq_zero.mp (LinearMap.ker_eq_top.mp h))
  omega

/-- **Irreducibility on a normal subgroup through a unipotent element.** Let `ρ` be a
two-dimensional irreducible representation of `G` and `N` a normal subgroup. If some `ρ g ≠ 1` is
unipotent and `g ^ n` lies in `N` for some `n` invertible in `k`, then `ρ` is irreducible on `N`. -/
theorem IsIrreducible.comp_subtype_of_isNilpotent_sub_one (h : ρ.IsIrreducible)
    (hV : finrank k V = 2) [N.Normal] (hg : IsNilpotent (ρ g - 1)) (hg1 : ρ g ≠ 1)
    (hgn : g ^ n ∈ N) (hn : (n : k) ≠ 0) : IsIrreducible (ρ.comp N.subtype) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  have : FiniteDimensional k V := Module.finite_of_finrank_eq_succ hV
  refine { eq_bot_or_eq_top := fun W ↦ ?_ }
  by_contra! hW
  have hpos : 0 < finrank k W.toSubmodule := Nat.pos_of_ne_zero fun h ↦
    hW.1 (Subrepresentation.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
  have hlt : finrank k W.toSubmodule < 2 := hV ▸ Submodule.finrank_lt
    fun h ↦ hW.2 (Subrepresentation.toSubmodule_injective h)
  have h₁ : finrank k W.toSubmodule = 1 := by omega
  have hWeq := W.toSubmodule_eq_ker_sub_one_of_finrank_eq_one hV h₁ hg hg1 hgn hn
  -- Every translate `ρ x W` is again an `N`-stable line, hence equal to `W`.
  have hstable (x : G) {v : V} (hv : v ∈ W.toSubmodule) : ρ x v ∈ W.toSubmodule := by
    let e : V ≃ₗ[k] V := LinearEquiv.ofLinearMap (ρ x) (ρ x⁻¹)
      (by ext; simp) (by ext; simp)
    let Wx : Subrepresentation (ρ.comp N.subtype) :=
      ⟨W.toSubmodule.map (ρ x), by
        rintro ⟨y, hy⟩ _ ⟨u, hu, rfl⟩
        refine ⟨ρ (x⁻¹ * y * x) u, W.apply_mem_toSubmodule ⟨_, ‹N.Normal›.conj_mem' y hy x⟩ hu,
          ?_⟩
        simp [← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩
    have hWx : finrank k Wx.toSubmodule = 1 := by
      rw [← h₁]
      exact LinearEquiv.finrank_map_eq e W.toSubmodule
    rw [hWeq, ← Wx.toSubmodule_eq_ker_sub_one_of_finrank_eq_one hV hWx hg hg1 hgn hn]
    exact Submodule.mem_map_of_mem hv
  -- So `W` is a proper nonzero subrepresentation of `ρ`, contradicting irreducibility.
  obtain hbot | htop := h.eq_bot_or_eq_top ⟨W.toSubmodule, fun x _ hv ↦ hstable x hv⟩
  · have hbot : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule hbot
    exact hW.1 (Subrepresentation.toSubmodule_injective hbot)
  · have htop : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule htop
    exact hW.2 (Subrepresentation.toSubmodule_injective htop)

end Representation
