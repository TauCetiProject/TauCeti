/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.GroupTheory.GroupExtension.Defs
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.RepresentationTheory.ToMultiplicative
public import TauCeti.RingTheory.UnitSubsetSums
import Mathlib.GroupTheory.GroupExtension.Basic
import TauCeti.RepresentationTheory.Homological.GroupHomology.CentralElement
import TauCeti.RepresentationTheory.Homological.GroupHomology.CrossEffect
import TauCeti.RepresentationTheory.Pi.Basic

/-!
# Scalar acyclicity and the homology of affine groups

Let `R` be a commutative ring with unit subset sums (`TauCeti.HasUnitSubsetSums`), for instance an
infinite field, and let `U` be an `R`-module with an `R`-linear action `ρ` of a group `L`. Suppose
that every unit of `R` acts on `U` as a central element of `L` does. Then the additive group `U`
does not contribute to the homology of `U ⋊ L` with trivial coefficients `V`:

* the inclusion of `L` in `U ⋊ L` induces isomorphisms on homology;
* `Hᵢ(L, Hⱼ(U, V)) = 0` for all `j > 0` and all `i`.

The first statement is a consequence of the second through the Hochschild–Serre spectral sequence,
but both are proved here directly, by the same argument. For `c` in `R`, multiplication by `c` on
`U` induces an endomorphism `F(c)` of `Hₙ(U ⋊ L, V)`, respectively of `Hᵢ(L, Hⱼ(U, V))`.

* For a unit `c`, `F(c)` is the identity, because central elements of `L` act trivially.
* `F` is a polynomial function: `∑_I (-1)^|I| F(∑_(i ∉ I) aᵢ) = 0` for every family of more than
  `n`, respectively `j`, elements `aᵢ` of `R`. This is the vanishing of the higher cross effects
  of group homology, `TauCeti.groupHomology.sum_powerset_map_eq_zero`, for the group `U^m ⋊ L`.

Now choose the `aᵢ` such that all their nonempty partial sums are units. Then every term of the
alternating sum is known but the one for `F(0)`, and it follows that `F(0)` is the identity too. But
multiplication by `0` factors through `L` in the first case, and is zero in the second.

## Main definitions

* `TauCeti.groupHomology.mulAutRepresentation`: the representation of `L` on `Hₙ(N, V)`, for a group
  `L` acting by automorphisms on a group `N`.

## Main results

* `TauCeti.groupHomology.isIso_map_semidirectProduct_inr`: the inclusion `L → U ⋊ L` induces
  isomorphisms on homology.
* `TauCeti.groupHomology.isIso_map_splitting`: the same for the splitting of a group extension.
* `TauCeti.groupHomology.isZero_mulAutRepresentation`: `Hᵢ(L, Hⱼ(U, V)) = 0` for `j > 0`.
* `TauCeti.groupHomology.isZero_mulAutRepresentation_units`: `Hᵢ(Rˣ, Hⱼ(U, V)) = 0` for `j > 0`.

## References

* A. A. Suslin, *Homology of `GLₙ`, characteristic classes and Milnor K-theory*, Trudy Mat. Inst.
  Steklov. 165 (1984), 188–204, Corollary 1.8 and Theorem 1.9, for infinite fields.
* Yu. P. Nesterenko, A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, §1. Families all of whose partial sums
  are units, and the alternating sums over their subsets, are used there in the same way.
-/

public section

noncomputable section

open CategoryTheory Limits Rep Multiplicative
open scoped Finset

universe u

namespace TauCeti.groupHomology

variable {k R L : Type u} {U W : Type u} [CommRing k] [CommRing R] [Group L]
  [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]

section Map

variable {ρ : Representation R L U} {σ : Representation R L W}

/-- An intertwining map `f : U → W` induces a homomorphism `U ⋊ L → W ⋊ L`. -/
private def semidirectMap (f : U →ₗ[R] W) (hf : ∀ l u, f (ρ l u) = σ l (f u)) :
    Multiplicative U ⋊[ρ.toMulAut] L →* Multiplicative W ⋊[σ.toMulAut] L :=
  SemidirectProduct.map f.toAddMonoidHom.toMultiplicative (MonoidHom.id L)
    fun l ↦ MonoidHom.ext fun u ↦ toAdd.injective (by simp [hf])

private theorem semidirectMap_left (f : U →ₗ[R] W) (hf : ∀ l u, f (ρ l u) = σ l (f u))
    (g : Multiplicative U ⋊[ρ.toMulAut] L) :
    (semidirectMap f hf g).left = ofAdd (f g.left.toAdd) := by
  rfl

private theorem semidirectMap_right (f : U →ₗ[R] W) (hf : ∀ l u, f (ρ l u) = σ l (f u))
    (g : Multiplicative U ⋊[ρ.toMulAut] L) : (semidirectMap f hf g).right = g.right := by
  rfl

end Map

variable (ρ : Representation R L U)

/-- The endomorphism `(u, l) ↦ (c • u, l)` of `U ⋊ L`. -/
private def smulHom (c : R) :
    Multiplicative U ⋊[ρ.toMulAut] L →* Multiplicative U ⋊[ρ.toMulAut] L :=
  semidirectMap (c • LinearMap.id) fun l u ↦ by simp

/-- The endomorphism of `U^ι ⋊ L` replacing the coordinates in `I` by `0`. -/
private def killHom {ι : Type u} [DecidableEq ι] (I : Finset ι) :
    Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L →*
      Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L :=
  semidirectMap (LinearMap.pi fun i ↦ if i ∈ I then 0 else LinearMap.proj i) fun l u ↦ by
    ext i
    by_cases hi : i ∈ I <;> simp [hi]

private theorem killHom_left {ι : Type u} [DecidableEq ι] (I : Finset ι)
    (g : Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L) (i : ι) :
    (killHom ρ I g).left.toAdd i = if i ∈ I then 0 else g.left.toAdd i := by
  rw [killHom, semidirectMap_left, toAdd_ofAdd, LinearMap.pi_apply]
  split_ifs <;> rfl

private theorem killHom_right {ι : Type u} [DecidableEq ι] (I : Finset ι)
    (g : Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L) :
    (killHom ρ I g).right = g.right :=
  semidirectMap_right ..

/-- The subgroup of `U^ι ⋊ L` where the `i`-th coordinate vanishes. -/
private def coordSubgroup {ι : Type u} (i : ι) :
    Subgroup (Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L) where
  carrier := {g | g.left.toAdd i = 0}
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at hg hh ⊢
    simp [hg, hh]
  one_mem' := by simp
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    simp [hg]

/-- The alternating sum over the subsets of `ι` of the endomorphisms `killHom` vanishes on
homology in degrees below the cardinality of `ι`. -/
private theorem sum_map_killHom {ι : Type u} [Fintype ι] [DecidableEq ι] (V : Type u)
    [AddCommGroup V] [Module k V] {n : ℕ} (hn : n < Fintype.card ι) :
    ∑ I : Finset ι, (-1 : ℤ) ^ #I • groupHomology.map (killHom ρ I)
      (isIntertwiningMap_trivial (R := k) V (killHom ρ I)).toRes n = 0 := by
  rw [← Finset.powerset_univ]
  refine groupHomology.sum_powerset_map_eq_zero (coordSubgroup ρ) Finset.univ ?_ ?_ ?_
    (fun I ↦ by ext; simp) (by simpa using hn)
  · refine fun i _ I _ ↦ MonoidHom.ext fun g ↦ SemidirectProduct.ext
      (toAdd.injective (funext fun j ↦ ?_)) ?_
    · simp only [killHom_left, MonoidHom.comp_apply, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> tauto
    · simp [killHom_right]
  · refine fun i _ g (hg : g.left.toAdd i = 0) ↦ SemidirectProduct.ext
      (toAdd.injective (funext fun j ↦ ?_)) ?_
    · rw [killHom_left]
      split_ifs with h
      · rw [Finset.mem_singleton.1 h, hg]
      · rfl
    · simp [killHom_right]
  · intro i _ I hi g
    have hk := killHom_left ρ I g i
    rw [ite_eq_right hi] at hk
    change (g⁻¹ * killHom ρ I g).left.toAdd i = 0
    simp [hk]

/-- The maps induced on `Hₙ(U ⋊ L, V)` by the scalars of `U` are a polynomial function of the
scalar: their alternating sums over the partial sums of more than `n` scalars vanish. -/
private theorem sum_map_smulHom {ι : Type u} [Fintype ι] [DecidableEq ι] (V : Type u)
    [AddCommGroup V] [Module k V] (a : ι → R) {n : ℕ} (hn : n < Fintype.card ι) :
    ∑ I : Finset ι, (-1 : ℤ) ^ #I • groupHomology.map (smulHom ρ (∑ i ∈ Iᶜ, a i))
      (isIntertwiningMap_trivial (R := k) V (smulHom ρ (∑ i ∈ Iᶜ, a i))).toRes n = 0 := by
  let d : Multiplicative U ⋊[ρ.toMulAut] L →*
      Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L :=
    semidirectMap (LinearMap.pi fun i ↦ a i • LinearMap.id) fun l u ↦ by ext; simp
  let s : Multiplicative (ι → U) ⋊[(Representation.pi fun _ : ι ↦ ρ).toMulAut] L →*
      Multiplicative U ⋊[ρ.toMulAut] L :=
    semidirectMap (∑ i, LinearMap.proj i) fun l u ↦ by simp
  have h (I : Finset ι) : smulHom ρ (∑ i ∈ Iᶜ, a i) = (s.comp (killHom ρ I)).comp d := by
    refine MonoidHom.ext fun g ↦ SemidirectProduct.ext (toAdd.injective ?_) rfl
    simp only [MonoidHom.comp_apply, s, d, smulHom, semidirectMap_left, toAdd_ofAdd,
      LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      killHom_left, LinearMap.pi_apply, Finset.sum_smul]
    simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  have h0 := congr(groupHomology.map d (isIntertwiningMap_trivial (R := k) V d).toRes n ≫
    $(sum_map_killHom (k := k) ρ V hn) ≫
      groupHomology.map s (isIntertwiningMap_trivial (R := k) V s).toRes n)
  rw [zero_comp, comp_zero, Preadditive.sum_comp, Preadditive.comp_sum] at h0
  refine (Finset.sum_congr rfl fun I _ ↦ ?_).trans h0
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, groupHomology.map_trivial_comp_map,
    groupHomology.map_trivial_comp_map]
  exact congrArg _ (_root_.groupHomology.map_congr (h I) (by ext; simp) n)

/-- Let `F` be a function on a ring with unit subset sums. If the alternating sums
`∑_I (-1)^|I| F(∑_(i ∉ I) aᵢ)` over families `a` of a given positive length vanish, and `F` takes
the value `e` at every unit, then `F 0 = e`: all terms but the one with `I` everything are known. -/
private theorem apply_zero_eq_of_isUnit [HasUnitSubsetSums R] {M : Type*} [AddCommGroup M]
    (F : R → M) (n : ℕ) (hF : ∀ a : ULift.{u} (Fin (n + 1)) → R,
      ∑ I : Finset (ULift.{u} (Fin (n + 1))), (-1 : ℤ) ^ #I • F (∑ i ∈ Iᶜ, a i) = 0) {e : M}
    (he : ∀ c : Rˣ, F c = e) : F 0 = e := by
  obtain ⟨a, ha⟩ := HasUnitSubsetSums.exists_isUnit_sum R (ULift.{u} (Fin (n + 1)))
  have h : ∑ I : Finset (ULift.{u} (Fin (n + 1))), (-1 : ℤ) ^ #I • (F (∑ i ∈ Iᶜ, a i) - e) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hF, ← Finset.sum_smul, ← Finset.powerset_univ]
    rw [Finset.sum_powerset_neg_one_pow_card_of_nonempty Finset.univ_nonempty, zero_smul, sub_zero]
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _) fun I _ hI ↦ ?_] at h
  · simpa [sub_eq_zero, IsUnit.smul_eq_zero] using h
  · obtain ⟨c, hc⟩ := ha Iᶜ (by rwa [← Finset.ne_empty_iff_nonempty, Ne, Finset.compl_eq_empty_iff])
    rw [← hc, he, sub_self, smul_zero]

section SemidirectProduct

variable [HasUnitSubsetSums R] (V : Type u) [AddCommGroup V] [Module k V]

/-- If the units of `R` act on `U` through central elements of `L`, then `(u, l) ↦ (0, l)` induces
the identity on the homology of `U ⋊ L`. -/
private theorem map_smulHom_zero (hρ : ∀ c : Rˣ, ∃ z ∈ Subgroup.center L, ∀ u, ρ z u = (c : R) • u)
    (n : ℕ) : groupHomology.map (smulHom ρ 0)
      (isIntertwiningMap_trivial (R := k) V (smulHom ρ 0)).toRes n = 𝟙 _ := by
  refine apply_zero_eq_of_isUnit (fun c ↦ groupHomology.map (smulHom ρ c)
    (isIntertwiningMap_trivial (R := k) V (smulHom ρ c)).toRes n) n
    (fun a ↦ sum_map_smulHom ρ V a (by simp)) fun c ↦ ?_
  -- for a unit `c`, the endomorphism is conjugation by the central element which acts as `c`
  obtain ⟨z, hz, hzc⟩ := hρ c
  refine groupHomology.map_eq_id_of_inner (SemidirectProduct.inr z⁻¹) _ (fun g ↦ ?_) _ _
    (fun v ↦ (LinearMap.congr_fun
      (Representation.IsIntertwiningMap.toRes_hom_toLinearMap _) v).trans (by simp)) n
  refine SemidirectProduct.ext (toAdd.injective ?_) ?_
  · simp [smulHom, semidirectMap_left, hzc]
  · simp [smulHom, semidirectMap_right, ← Subgroup.mem_center_iff.1 hz g.right]

/-- **Semidirect products with a module have the homology of the acting group.** Let `L` act
linearly on a module `U` over a commutative ring `R` with unit subset sums, such that every unit of
`R` acts on `U` as some central element of `L` does. Then the inclusion of `L` in `U ⋊ L` induces
isomorphisms on homology with trivial coefficients. -/
theorem isIso_map_semidirectProduct_inr
    (hρ : ∀ c : Rˣ, ∃ z ∈ Subgroup.center L, ∀ u, ρ z u = (c : R) • u) (n : ℕ) :
    IsIso (groupHomology.map (SemidirectProduct.inr : L →* Multiplicative U ⋊[ρ.toMulAut] L)
      (isIntertwiningMap_trivial (R := k) V _).toRes n) := by
  refine ⟨groupHomology.map SemidirectProduct.rightHom
    (isIntertwiningMap_trivial (R := k) V _).toRes n, ?_, ?_⟩
  · rw [groupHomology.map_trivial_comp_map, ← _root_.groupHomology.map_id]
    exact _root_.groupHomology.map_congr SemidirectProduct.rightHom_comp_inr (by ext; simp) n
  · rw [groupHomology.map_trivial_comp_map, ← map_smulHom_zero ρ V hρ]
    refine _root_.groupHomology.map_congr (MonoidHom.ext fun g ↦
      SemidirectProduct.ext (toAdd.injective ?_) ?_) (by ext; simp) n
    · simp [smulHom, semidirectMap_left]
    · simp [smulHom, semidirectMap_right]

end SemidirectProduct

section Splitting

omit [CommRing R] [AddCommGroup U] [Module R U] in
/-- With trivial coefficients, an isomorphism of groups induces isomorphisms on homology. -/
private theorem isIso_map_mulEquiv {G : Type u} [Group G] (e : L ≃* G) (V : Type u)
    [AddCommGroup V] [Module k V] (n : ℕ) :
    IsIso (groupHomology.map (e : L →* G) (isIntertwiningMap_trivial (R := k) V _).toRes n) := by
  refine ⟨groupHomology.map (e.symm : G →* L)
    (isIntertwiningMap_trivial (R := k) V _).toRes n, ?_, ?_⟩ <;>
  · rw [groupHomology.map_trivial_comp_map, ← _root_.groupHomology.map_id]
    exact _root_.groupHomology.map_congr (by ext; simp) (by ext; simp) n

/-- **Split extensions by a module have the homology of the quotient.** Let `s : L → G` be a
splitting of an extension of `L` by the additive group of a module `U` over a commutative ring `R`
with unit subset sums, such that the conjugation action of `L` on `U` is an `R`-linear
representation `ρ`, and every unit of `R` acts on `U` as some central element of `L` does. Then `s`
induces isomorphisms on homology with trivial coefficients. -/
theorem isIso_map_splitting [HasUnitSubsetSums R] {G : Type u} [Group G]
    {S : GroupExtension (Multiplicative U) G L} (s : S.Splitting)
    (hs : ∀ l u, S.inl (ofAdd (ρ l u)) = s l * S.inl (ofAdd u) * (s l)⁻¹)
    (hρ : ∀ c : Rˣ, ∃ z ∈ Subgroup.center L, ∀ u, ρ z u = (c : R) • u)
    (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    IsIso (groupHomology.map (s : L →* G) (isIntertwiningMap_trivial (R := k) V _).toRes n) := by
  have hφ : ρ.toMulAut = s.conjAct := MonoidHom.ext fun l ↦ MulEquiv.ext fun u ↦
    S.inl_injective <| by
      simpa [GroupExtension.Splitting.conjAct, S.inl_conjAct_comm] using hs l u.toAdd
  have h := isIso_map_semidirectProduct_inr (k := k) ρ V hρ n
  rw [hφ] at h
  have he : (s.semidirectProductMulEquiv : Multiplicative U ⋊[s.conjAct] L →* G).comp
      SemidirectProduct.inr = (s : L →* G) := by
    ext l
    -- `semidirectProductMulEquiv` is defined by `(u, l) ↦ S.inl u * s l`
    change S.inl 1 * s l = s l
    rw [map_one, one_mul]
  have h' := groupHomology.map_trivial_comp_map (k := k) V
    (SemidirectProduct.inr : L →* Multiplicative U ⋊[s.conjAct] L)
    (s.semidirectProductMulEquiv : Multiplicative U ⋊[s.conjAct] L →* G) n
  rw [he] at h'
  rw [← h']
  exact IsIso.comp_isIso' h (isIso_map_mulEquiv _ V n)

end Splitting

section Acyclicity

section MulAut

variable {N : Type u} [Group N] (φ : L →* MulAut N) (V : Type u) [AddCommGroup V] [Module k V]

variable (k) in
/-- An action `φ` of `L` by automorphisms of a group `N` makes the homology `Hₙ(N, V)` with trivial
coefficients a representation of `L`. -/
def mulAutRepresentation (n : ℕ) :
    Representation k L (groupHomology (Rep.trivial k N V) n) where
  toFun l := (groupHomology.map (φ l).toMonoidHom
    (isIntertwiningMap_trivial (R := k) V (φ l).toMonoidHom).toRes n).hom
  map_one' := by
    rw [Module.End.one_eq_id, ← ModuleCat.hom_id, ← _root_.groupHomology.map_id]
    exact congrArg _ (_root_.groupHomology.map_congr (by ext; simp) (by ext; simp) n)
  map_mul' l l' := by
    rw [Module.End.mul_eq_comp, ← ModuleCat.hom_comp, groupHomology.map_trivial_comp_map]
    exact congrArg _ (_root_.groupHomology.map_congr (by ext; simp) (by ext; simp) n)

/-- An element `l` acts on `Hₙ(N, V)` by the map induced by the automorphism `φ l` of `N`. -/
@[simp]
theorem mulAutRepresentation_apply (n : ℕ) (l : L) :
    mulAutRepresentation k φ V n l = (groupHomology.map (φ l).toMonoidHom
      (isIntertwiningMap_trivial (R := k) V (φ l).toMonoidHom).toRes n).hom :=
  (rfl)

variable {φ} in
/-- An endomorphism of `N` commuting with the action of `L` induces an endomorphism of the
representation `Hₙ(N, V)` of `L`. -/
private def mulAutEnd (f : N →* N) (hf : ∀ l x, f (φ l x) = φ l (f x)) (n : ℕ) :
    Rep.of (mulAutRepresentation k φ V n) ⟶ Rep.of (mulAutRepresentation k φ V n) :=
  Rep.ofHom ⟨(groupHomology.map f (isIntertwiningMap_trivial (R := k) V f).toRes n).hom,
    fun l ↦ by
      rw [mulAutRepresentation_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp,
        groupHomology.map_trivial_comp_map, groupHomology.map_trivial_comp_map]
      exact congrArg _ (_root_.groupHomology.map_congr
        (MonoidHom.ext fun x ↦ hf l x) (by ext; simp) n)⟩

/-- The underlying linear map of `mulAutEnd` is the map induced on homology. -/
private theorem forget₂_map_mulAutEnd (f : N →* N)
    (hf : ∀ l x, f (φ l x) = φ l (f x)) (n : ℕ) :
    (forget₂ (Rep k L) (ModuleCat k)).map (mulAutEnd V f hf n) =
      groupHomology.map f (isIntertwiningMap_trivial (R := k) V f).toRes n :=
  rfl

end MulAut

/-- Multiplication by `c` on `U`, in multiplicative notation. -/
private abbrev mulSmul (U : Type u) [AddCommGroup U] [Module R U] (c : R) :
    Multiplicative U →* Multiplicative U :=
  (c • LinearMap.id : U →ₗ[R] U).toAddMonoidHom.toMultiplicative

/-- The alternating sums of `sum_map_smulHom` for the group `U` itself. -/
private theorem sum_map_mulSmul {ι : Type u} [Fintype ι] [DecidableEq ι] (V : Type u)
    [AddCommGroup V] [Module k V] (a : ι → R) {n : ℕ} (hn : n < Fintype.card ι) :
    ∑ I : Finset ι, (-1 : ℤ) ^ #I • groupHomology.map (mulSmul U (∑ i ∈ Iᶜ, a i))
      (isIntertwiningMap_trivial (R := k) V _).toRes n = 0 := by
  let σ : Representation R PUnit.{u + 1} U := 1
  let j : Multiplicative U →* Multiplicative U ⋊[σ.toMulAut] PUnit.{u + 1} := SemidirectProduct.inl
  let r : Multiplicative U ⋊[σ.toMulAut] PUnit.{u + 1} →* Multiplicative U :=
    SemidirectProduct.lift (MonoidHom.id _) 1 fun l ↦ by ext; simp [σ]
  have h (c : R) : mulSmul U c = (r.comp (smulHom σ c)).comp j := by
    ext u
    simp [r, j, smulHom, SemidirectProduct.lift, semidirectMap_left]
  have h0 := congr(groupHomology.map j (isIntertwiningMap_trivial (R := k) V j).toRes n ≫
    $(sum_map_smulHom (k := k) σ V a hn) ≫
      groupHomology.map r (isIntertwiningMap_trivial (R := k) V r).toRes n)
  rw [zero_comp, comp_zero, Preadditive.sum_comp, Preadditive.comp_sum] at h0
  refine (Finset.sum_congr rfl fun I _ ↦ ?_).trans h0
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, groupHomology.map_trivial_comp_map,
    groupHomology.map_trivial_comp_map]
  exact congrArg _ (_root_.groupHomology.map_congr (h _) (by ext; simp) n)

/-- **Scalar acyclicity.** Let `L` act linearly on a module `U` over a commutative ring `R` with
unit subset sums, such that every unit of `R` acts on `U` as some central element of `L` does. Then
`Hᵢ(L, Hⱼ(U, V)) = 0` for every `j > 0` and every `i`, where `V` has the trivial action of `U`. -/
theorem isZero_mulAutRepresentation [HasUnitSubsetSums R]
    (hρ : ∀ c : Rˣ, ∃ z ∈ Subgroup.center L, ∀ u, ρ z u = (c : R) • u)
    (V : Type u) [AddCommGroup V] [Module k V] (i j : ℕ) :
    IsZero (groupHomology (Rep.of (mulAutRepresentation k ρ.toMulAut V (j + 1))) i) := by
  let A := Rep.of (mulAutRepresentation k ρ.toMulAut V (j + 1))
  let m (c : R) : A ⟶ A := mulAutEnd V (mulSmul U c) (fun l x ↦ by simp) (j + 1)
  let F := forget₂ (Rep k L) (ModuleCat k)
  have hm (a : ULift.{u} (Fin (j + 1 + 1)) → R) :
      ∑ I : Finset (ULift.{u} (Fin (j + 1 + 1))), (-1 : ℤ) ^ #I • m (∑ i ∈ Iᶜ, a i) = 0 := by
    apply F.map_injective
    simp only [F.map_sum, F.map_zsmul, F.map_zero, F, m, forget₂_map_mulAutEnd]
    exact sum_map_mulSmul V a (by simp)
  -- a unit `c` acts on `Hᵢ(L, A)` as the identity, being the action of a central element of `L`
  have h1 (c : Rˣ) : (_root_.groupHomology.functor k L i).map (m c) = 𝟙 _ := by
    obtain ⟨z, hz, hzc⟩ := hρ c
    refine groupHomology.map_eq_id_of_commute (fun g ↦ (Subgroup.mem_center_iff.1 hz g).symm) _
      (fun a ↦ ?_) i
    have h : (ρ.toMulAut z).toMonoidHom = mulSmul U (c : R) := by ext; simp [hzc]
    have h' := _root_.groupHomology.map_congr h
      (φ := (isIntertwiningMap_trivial (R := k) V _).toRes)
      (ψ := (isIntertwiningMap_trivial (R := k) V _).toRes) (by ext; simp) (j + 1)
    exact congr(ModuleCat.Hom.hom $h' a).symm
  -- multiplication by `0` factors through the trivial group, so is zero on `Hⱼ₊₁(U, V)`
  have h0 : m 0 = 0 := by
    have h : (1 : PUnit.{u + 1} →* Multiplicative U).comp (1 : Multiplicative U →* PUnit.{u + 1}) =
      mulSmul U (0 : R) := by ext; simp
    apply F.map_injective
    rw [F.map_zero, forget₂_map_mulAutEnd, ← _root_.groupHomology.map_congr h
      (φ := (isIntertwiningMap_trivial (R := k) V _).toRes)
      (ψ := (isIntertwiningMap_trivial (R := k) V _).toRes) (by ext; simp) (j + 1),
      ← groupHomology.map_trivial_comp_map]
    rw [(isZero_groupHomology_succ_of_subsingleton (Rep.trivial k PUnit.{u + 1} V) j).eq_of_tgt
      (_root_.groupHomology.map (1 : Multiplicative U →* PUnit.{u + 1}) _ _) 0, zero_comp]
  have h := apply_zero_eq_of_isUnit (fun c ↦ (_root_.groupHomology.functor k L i).map (m c)) (j + 1)
    (fun a ↦ by
      simp_rw [← Functor.map_zsmul, ← Functor.map_sum, hm, Functor.map_zero]) h1
  rw [h0, Functor.map_zero] at h
  exact (IsZero.iff_id_eq_zero _).2 h.symm

/-- **Scalar acyclicity for the group of units.** For a module `U` over a commutative ring `R` with
unit subset sums, `Hᵢ(Rˣ, Hⱼ(U, V)) = 0` for every `j > 0` and every `i`, where `Rˣ` acts on `U` by
scalar multiplication. -/
theorem isZero_mulAutRepresentation_units [HasUnitSubsetSums R] (V : Type u) [AddCommGroup V]
    [Module k V] (i j : ℕ) :
    IsZero (groupHomology (Rep.of (mulAutRepresentation k
      (Representation.ofDistribMulAction R Rˣ U).toMulAut V (j + 1))) i) :=
  isZero_mulAutRepresentation _ (fun c ↦ ⟨c, by simp [CommGroup.center_eq_top], fun u ↦ by
    simp [Representation.ofDistribMulAction_apply_apply, Units.smul_def]⟩) V i j

end Acyclicity

end TauCeti.groupHomology
