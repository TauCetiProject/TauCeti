/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.DeltaRingCat.Amitsur
public import TauCeti.RingTheory.AdicCompletion.Nilpotent
public import TauCeti.RingTheory.DeltaRing.WittVector
public import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
public import TauCeti.RingTheory.Prismatic.DeltaPair.Basic
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# The completed Amitsur complex as a cosimplicial `δ`-pair

Let `A` be a `δ`-ring on which `p` is a nonzerodivisor, `φ : A → R` a ring map into a ring that is
complete for the `I`-adic filtration, and `x ∈ I`. Sending every variable `zᵢ` to `x` maps the
cosimplicial `δ`-ring `[n] ↦ A⟦z₀, …, zₙ⟧` of `TauCeti.DeltaRingCat.completedAmitsur` to the
constant cosimplicial ring `R`. This is the cosimplicial `δ`-pair
`TauCeti.DeltaPairCat.completedAmitsur`. It is augmented by the `δ`-pair `(A, R)`, and its terms
are bounded exactly when `R` has bounded `p^∞`-torsion.

The main example is `TauCeti.DeltaPairCat.wittVectorCompletedAmitsur`, with terms
`W(k)⟦z₀, …, zₙ⟧ → 𝒪 / ϖᵐ`, `zᵢ ↦ ϖ`, for a perfect ring `k` of characteristic `p` and a
`W(k)`-algebra `𝒪` with an element `ϖ`, for instance the ring of integers of a totally ramified
extension of `W(k)[1/p]` with a uniformizer `ϖ`.

## Main definitions

* `TauCeti.DeltaPairCat.completedAmitsur`: the cosimplicial `δ`-pair `[n] ↦ (A⟦z₀, …, zₙ⟧, R)`.
* `TauCeti.DeltaPairCat.augmentedCompletedAmitsur`: its augmentation by `(A, R)`.
* `TauCeti.DeltaPairCat.completedAmitsurMap`: its functoriality in `R`, for instance the reduction
  maps between the complexes for `𝒪 / ϖᵐ`.
* `TauCeti.DeltaPairCat.wittVectorCompletedAmitsur`: the case `A = W(k)` and `R = 𝒪 / ϖᵐ`.

## Main results

* `TauCeti.DeltaPairCat.isBounded_completedAmitsur_iff`: boundedness of the terms.
* `TauCeti.DeltaPairCat.isBounded_wittVectorCompletedAmitsur`: if `ϖ` divides `p` in `𝒪`, then the
  terms for `𝒪 / ϖᵐ` are bounded.

## References

* B. Antieau, A. Krause, T. Nikolaus, *On the K-theory of `ℤ/pⁿ`*,
  [arXiv:2405.04329](https://arxiv.org/abs/2405.04329), §2.3.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.DeltaPairCat

open DeltaRing

variable {p : ℕ} [Fact p.Prime] {A R S : Type u} [CommRing A] [DeltaRing p A] [CommRing R]
  [CommRing S] (hA : IsRegular (p : A)) (φ : A →+* R) (I : Ideal R) [IsAdicComplete I R] {x : R}
  (hx : x ∈ I)

/-- **The completed Amitsur complex as a cosimplicial `δ`-pair**: for `R` complete for the `I`-adic
filtration and `x ∈ I`, its term in degree `n` is the map `A⟦z₀, …, zₙ⟧ → R` extending
`φ : A → R` by `zᵢ ↦ x`, and a monotone map `g` acts by `zᵢ ↦ z_{g i}` and by the identity
of `R`. -/
noncomputable abbrev completedAmitsur : CosimplicialObject (DeltaPairCat.{u} p) where
  obj n :=
    { left := (DeltaRingCat.completedAmitsur p A hA).obj n
      right := .of R
      hom := CommRingCat.ofHom (MvPowerSeries.adicEval₂Hom φ I fun _ ↦ hx) }
  map g :=
    { left := (DeltaRingCat.completedAmitsur p A hA).map g
      right := 𝟙 _
      w := by
        ext1
        simpa using MvPowerSeries.adicEval₂Hom_comp_rename φ I (fun _ ↦ hx) _ }
  map_id _ := Comma.hom_ext _ _ ((DeltaRingCat.completedAmitsur p A hA).map_id _) rfl
  map_comp _ _ := Comma.hom_ext _ _ ((DeltaRingCat.completedAmitsur p A hA).map_comp _ _)
    (Category.comp_id _).symm

-- The next two lemmas are not `simp` lemmas: `simp` unfolds the term in degree `n` of the
-- cosimplicial object first, so that their left-hand sides never match.
/-- The structure map `A⟦z₀, …, zₙ⟧ → R` of the completed Amitsur complex sends each `zᵢ`
to `x`. -/
theorem structureMap_completedAmitsur_X (n : SimplexCategory) (i : Fin (n.len + 1)) :
    ((completedAmitsur hA φ I hx).obj n).structureMap (MvPowerSeries.X i : MvPowerSeries _ A) =
      x := by
  rw [structureMap, CommRingCat.hom_ofHom, MvPowerSeries.adicEval₂Hom_X]

/-- The structure map `A⟦z₀, …, zₙ⟧ → R` of the completed Amitsur complex restricts to `φ` on the
constants. -/
theorem structureMap_completedAmitsur_C (n : SimplexCategory) (a : A) :
    ((completedAmitsur hA φ I hx).obj n).structureMap (MvPowerSeries.C a : MvPowerSeries _ A) =
      φ a := by
  rw [structureMap, CommRingCat.hom_ofHom, MvPowerSeries.adicEval₂Hom_C]

/-- The completed Amitsur complex of `φ : A → R` and `x`, augmented by the `δ`-pair `(A, R)`: the
augmentation is the inclusion of the constants `A → A⟦z₀, …, zₙ⟧` and the identity of `R`. -/
noncomputable abbrev augmentedCompletedAmitsur :
    CosimplicialObject.Augmented (DeltaPairCat.{u} p) where
  left := of p φ
  right := completedAmitsur hA φ I hx
  hom :=
    { app n :=
        { left := (DeltaRingCat.augmentedCompletedAmitsur p A hA).hom.app n
          right := 𝟙 _
          w := by
            ext1
            simpa using MvPowerSeries.adicEval₂Hom_comp_C φ I fun _ ↦ hx }
      naturality _ _ g := Comma.hom_ext _ _
        ((DeltaRingCat.augmentedCompletedAmitsur p A hA).hom.naturality g) rfl }

section Functoriality

variable {φ I} {φ' : A →+* S} {J : Ideal S} [IsAdicComplete J S] {y : S} (hy : y ∈ J)

/-- **Functoriality of the completed Amitsur complex in `R`**: a ring map `ψ : R → S` with
`ψ ∘ φ = φ'` and `ψ x = y` induces a map from the completed Amitsur complex of `φ : A → R` and `x`
to the one of `φ' : A → S` and `y`, which is the identity on `A⟦z₀, …, zₙ⟧`. -/
noncomputable abbrev completedAmitsurMap (ψ : R →+* S) (h : ψ.comp φ = φ') (hxy : ψ x = y) :
    completedAmitsur hA φ I hx ⟶ completedAmitsur hA φ' J hy where
  app _ :=
    { left := 𝟙 _
      right := CommRingCat.ofHom ψ
      w := by
        subst h hxy
        ext1
        simpa using (MvPowerSeries.comp_adicEval₂Hom φ I (fun _ ↦ hx) ψ J fun _ ↦ hy).symm }
  naturality _ _ _ := Comma.hom_ext _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- The identity of `R` induces the identity of the completed Amitsur complex. -/
theorem completedAmitsurMap_id :
    completedAmitsurMap hA hx hx (RingHom.id R) φ.id_comp rfl = 𝟙 _ :=
  NatTrans.ext <| funext fun _ ↦ Comma.hom_ext _ _ rfl CommRingCat.ofHom_id

/-- The maps of completed Amitsur complexes induced by ring maps are compatible with
composition. -/
theorem completedAmitsurMap_comp {T : Type u} [CommRing T] {φ'' : A →+* T} {K : Ideal T}
    [IsAdicComplete K T] {z : T} (hz : z ∈ K) (ψ : R →+* S) (h : ψ.comp φ = φ') (hxy : ψ x = y)
    (χ : S →+* T) (h' : χ.comp φ' = φ'') (hyz : χ y = z) :
    completedAmitsurMap hA hx hy ψ h hxy ≫ completedAmitsurMap hA hy hz χ h' hyz =
      completedAmitsurMap hA hx hz (χ.comp ψ) (by rw [RingHom.comp_assoc, h, h'])
        (by rw [RingHom.comp_apply, hxy, hyz]) :=
  NatTrans.ext <| funext fun _ ↦ Comma.hom_ext _ _ (Category.comp_id _)
    (CommRingCat.ofHom_comp _ _).symm

end Functoriality

/-- The terms of the completed Amitsur complex are bounded exactly when `R` has bounded
`p^∞`-torsion, since `p` is a nonzerodivisor on `A⟦z₀, …, zₙ⟧`. -/
theorem isBounded_completedAmitsur_iff (n : SimplexCategory) :
    isBounded p ((completedAmitsur hA φ I hx).obj n) ↔ Module.HasBoundedPowTorsion R p :=
  isBounded_iff.trans <| (and_iff_right <| .of_isSMulRegular
    (MvPowerSeries.isRegular_natCast_iff.mpr hA).left.isSMulRegular).trans
      Module.hasBoundedPowTorsion_natCast_iff

section WittVector

variable (p) (k : Type u) [CommRing k] [CharP k p] [PerfectRing k p] {𝒪 : Type u} [CommRing 𝒪]
  (φ : WittVector p k →+* 𝒪) (ϖ : 𝒪) (m : ℕ)

/-- **The completed Amitsur complex over the Witt vectors**: the cosimplicial `δ`-pair
`[n] ↦ (W(k)⟦z₀, …, zₙ⟧ → 𝒪 / ϖᵐ)` with `δ(zᵢ) = 0` and `zᵢ ↦ ϖ`, for a perfect ring `k` of
characteristic `p`, a ring map `W(k) → 𝒪` and `ϖ ∈ 𝒪`. -/
noncomputable abbrev wittVectorCompletedAmitsur : CosimplicialObject (DeltaPairCat.{u} p) :=
  completedAmitsur WittVector.isRegular_natCast ((Ideal.Quotient.mk (Ideal.span {ϖ} ^ m)).comp φ)
    ((Ideal.span {ϖ}).map (Ideal.Quotient.mk _))
    (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self ϖ))

/-- If `ϖ` divides `p` in `𝒪`, then the `δ`-pairs `W(k)⟦z₀, …, zₙ⟧ → 𝒪 / ϖᵐ` are bounded. -/
theorem isBounded_wittVectorCompletedAmitsur (h : ϖ ∣ (p : 𝒪)) (n : SimplexCategory) :
    isBounded p ((wittVectorCompletedAmitsur p k φ ϖ m).obj n) := by
  refine (isBounded_completedAmitsur_iff _ _ _ _ n).mpr
    (.of_forall_pow_smul_eq_zero (n := m) fun y ↦ ?_)
  have hpm : (p : 𝒪) ^ m ∈ Ideal.span {ϖ} ^ m :=
    Ideal.pow_mem_pow (Ideal.mem_span_singleton.mpr h) m
  rw [nsmul_eq_mul, Nat.cast_pow, ← map_natCast (Ideal.Quotient.mk _), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr hpm, zero_mul]

end WittVector

end TauCeti.DeltaPairCat
