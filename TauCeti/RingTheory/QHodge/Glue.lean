/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.ExactSquare
public import TauCeti.RingTheory.QHodge.NaiveFiltration
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.FilteredAlgebra.Localization
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Gluing naive `q`-Hodge filtrations

The naive `q`-Hodge filtration is defined through the rational comparison map, and in practice one
controls it one prime at a time, after `p`-completion. To pass from the completions to a global
ring one glues. Let

```
D  ⟶ D'
↓     ↓
K  ⟶ K'
```

be an exact square (`TauCeti.ExactSquare`), for example an arithmetic square, where `D'` is the
product of the `p`-completions of `D`, `K = D ⊗ ℚ` and `K' = D' ⊗ ℚ`. Let `Q' → D'`,
`c' : Q' → K'⟦X⟧` be a comparison datum for `D'` with parameter `h'`. Over `K` take the
trivial deformation `K⟦X⟧`. The glued ring `TauCeti.QHodge.Glue K c'` is the pullback of `Q'` and
`K⟦X⟧` over `K'⟦X⟧`. If `Q'` is `h'`-adically precomplete, it is a comparison datum for `D`, with
parameter `(h', X)`.

Let `F` and `F'` be filtrations of `D` and `D'` such that `F` maps into `F'`. The naive filtration
of the glued ring is the pullback of the naive filtration of `Q'` and of the filtration of `K⟦X⟧`
that combines `F K` with the `X`-adic one. The main result is that, for saturated `F` and
`h'`-adically precomplete `Q'`, it reduces onto `F` if the naive filtration of `Q'` reduces onto
`F'`, provided that the square of `F` is exact on the right, that is `F'ⁱ K' = F'ⁱ + Fⁱ K`. The
point is that the pullback square of the `n`-th steps is then exact on the right too: an element of
the `n`-th step of the filtration of `K'⟦X⟧` is decomposed one power of `X` at a time, and the
components in `Q'` converge `h'`-adically
(`TauCeti.QHodge.IsRationalComparison.exists_apply_add_map_eq`).

## Main definitions

* `TauCeti.QHodge.Glue`: the glued ring.
* `TauCeti.QHodge.IsRationalComparison.glueSelf`, `TauCeti.QHodge.IsRationalComparison.glueProj`:
  the element `(h', X)` and the projection to `D`.
* `TauCeti.QHodge.glueMapEquiv`: the ring glued from `D'⟦X⟧` is `D⟦X⟧`.

## Main results

* `TauCeti.QHodge.IsRationalComparison.isRationalComparison_glue`: the glued ring is a comparison
  datum for `D`, if `Q'` is precomplete.
* `TauCeti.QHodge.IsRationalComparison.bijective_quotientMap_pullbackFst`: if `Q'` is
  precomplete and `K' = D' + K`, the glued ring agrees with `Q'` modulo every element that becomes
  invertible in `K⟦X⟧`.
* `TauCeti.QHodge.naiveFiltration_glue_ideal`: the naive filtration of the glued ring is a pullback,
  if `F` maps into `F'`.
* `TauCeti.QHodge.IsRationalComparison.map_naiveFiltration_glue`: under the above conditions it maps
  onto `F` if the naive filtration of `Q'` maps onto `F'`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28 and
  Theorem 4.29, where the global `q`-Hodge filtration is glued from the `p`-complete ones and the
  rational one.
-/

public section

open PowerSeries

namespace TauCeti.QHodge

section RightExact

variable {Q' D' K K' : Type*} [CommRing Q'] [CommRing D'] [CommRing K] [CommRing K']
  [Algebra D' K'] [Algebra K K'] {h' : Q'} {π' : Q' →+* D'} {c' : Q' →+* K'⟦X⟧}
  {F' : AlgFiltration D'} {G : AlgFiltration K}

/-- One step of the approximation in `IsRationalComparison.exists_apply_add_map_eq`. -/
private theorem IsRationalComparison.exists_eq_add_X_mul (H' : IsRationalComparison h' π' c')
    {n : ℕ}
    (hπ' : F'.ideal n ≤ ((naiveFiltration F' c').ideal n).map π')
    (hK : ∀ z ∈ (F'.ideal n).map (algebraMap D' K'), ∃ a ∈ F'.ideal n, ∃ b ∈ G.ideal n,
      algebraMap D' K' a + algebraMap K K' b = z)
    {z : K'⟦X⟧} (hz : z ∈ (F'.map (algebraMap D' K')).powerSeries.ideal n) :
    ∃ y, ∃ b ∈ G.ideal n, algebraMap K K' b ∈ (F'.ideal n).map (algebraMap D' K') ∧
      ∃ w ∈ (F'.map (algebraMap D' K')).powerSeries.ideal (n - 1),
        c' y + C (algebraMap K K' b) + X * w = z := by
  have hz₀ : constantCoeff z ∈ (F'.ideal n).map (algebraMap D' K') := by
    simpa using AlgFiltration.mem_powerSeries_ideal.1 hz 0
  obtain ⟨a, ha, b, hb, hab⟩ := hK _ hz₀
  have hbK : algebraMap K K' b ∈ (F'.ideal n).map (algebraMap D' K') := by
    rw [eq_sub_of_add_eq' hab]
    exact sub_mem hz₀ (Ideal.mem_map_of_mem _ ha)
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective π' H'.surjective).1 (hπ' ha)
  obtain ⟨w, hw⟩ := X_dvd_iff.2 (show constantCoeff (z - c' y - C (algebraMap K K' b)) = 0 by
    rw [map_sub, map_sub, H'.constantCoeff_apply, constantCoeff_C, ← hab]; ring)
  refine ⟨y, b, hb, hbK, w, ?_, by rw [← hw]; ring⟩
  rw [naiveFiltration_ideal] at hy
  rw [← AlgFiltration.X_mul_mem_powerSeries_ideal_iff, ← hw]
  exact sub_mem (sub_mem hz hy) (by simpa using hbK)

/-- **Right exactness of the gluing square on the steps of the filtrations.** Let `Q'` be
`h'`-adically precomplete, let `F'` be a filtration of `D'` and `G` one of `K`, such that up to
degree `m`

* every element of `F'ⁱ` lifts to the `i`-th step of the naive filtration of `Q'`, and
* `F'ⁱ K'` is the sum of the images of `F'ⁱ` and `Gⁱ`.

Then every element in the `m`-th step of the combined filtration of `K'⟦X⟧` is the sum of the image
of an element in the `m`-th step of the naive filtration of `Q'` and the image of one in the `m`-th
step of the combined filtration of `K⟦X⟧`. -/
theorem IsRationalComparison.exists_apply_add_map_eq (H' : IsRationalComparison h' π' c')
    [IsPrecomplete (Ideal.span {h'}) Q'] {m : ℕ}
    (hπ' : ∀ i ≤ m, F'.ideal i ≤ ((naiveFiltration F' c').ideal i).map π')
    (hK : ∀ i ≤ m, ∀ z ∈ (F'.ideal i).map (algebraMap D' K'), ∃ a ∈ F'.ideal i, ∃ b ∈ G.ideal i,
      algebraMap D' K' a + algebraMap K K' b = z)
    {z : K'⟦X⟧} (hz : z ∈ (F'.map (algebraMap D' K')).powerSeries.ideal m) :
    ∃ y ∈ (naiveFiltration F' c').ideal m, ∃ u ∈ G.powerSeries.ideal m,
      c' y + PowerSeries.map (algebraMap K K') u = z := by
  -- write `z = z₀` and `zₖ = c' yₖ + bₖ + X zₖ₊₁`, with `zₖ` in the step `m - k`
  choose! y b hb hbK w hw hzw using fun k z (hz : z ∈ _) ↦ H'.exists_eq_add_X_mul (z := z)
    (hπ' _ (Nat.sub_le m k)) (hK _ (Nat.sub_le m k)) hz
  let Z (k : ℕ) : K'⟦X⟧ := k.rec z w
  have hZ (k : ℕ) : Z k ∈ (F'.map (algebraMap D' K')).powerSeries.ideal (m - k) := by
    induction k with
    | zero => exact hz
    | succ k ih => exact Nat.sub_add_eq m k 1 ▸ hw k (Z k) ih
  let u (k : ℕ) : K⟦X⟧ := .mk fun j ↦ b (k + j) (Z (k + j))
  have hu (k : ℕ) : u k = C (b k (Z k)) + X * u (k + 1) := by
    ext (_ | j)
    · simp [u]
    · simp [u, coeff_succ_X_mul, add_assoc, add_comm 1 j]
  -- the partial sums of `∑ h'ᵏ yₖ` converge to the required element
  let S (k : ℕ) : Q' := ∑ j ∈ Finset.range k, h' ^ j * y j (Z j)
  have hS (k : ℕ) : z - c' (S k) - PowerSeries.map (algebraMap K K') (u 0) =
      X ^ k * (Z k - PowerSeries.map (algebraMap K K') (u k)) := by
    induction k with
    | zero => simp [S, Z]
    | succ k ih =>
      have hZk : c' (y k (Z k)) + C (algebraMap K K' (b k (Z k))) + X * Z (k + 1) = Z k :=
        hzw k (Z k) (hZ k)
      have huk := congr(PowerSeries.map (algebraMap K K') $(hu k))
      simp only [map_add, map_mul, map_C, map_X] at huk
      simp only [S, Finset.sum_range_succ, map_add, map_mul, map_pow, H'.map_self] at ih ⊢
      linear_combination ih - X ^ k * hZk - X ^ k * huk
  obtain ⟨t, ht⟩ := IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem
    (I := Ideal.span {h'}) (u := S) fun k ↦ by
      simp [S, Finset.sum_range_succ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hzt : c' t + PowerSeries.map (algebraMap K K') (u 0) = z := by
    ext n
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1
      (by simpa [Ideal.span_singleton_pow] using ht (n + 1))
    have : X ^ (n + 1) ∣ z - (c' t + PowerSeries.map (algebraMap K K') (u 0)) := by
      refine ⟨Z (n + 1) - PowerSeries.map (algebraMap K K') (u (n + 1)) + c' s, ?_⟩
      have hs := congr(c' $hs)
      simp only [map_sub, map_mul, map_pow, H'.map_self] at hs
      linear_combination hS (n + 1) + hs
    symm
    simpa [sub_eq_zero] using X_pow_dvd_iff.1 this n n.lt_succ_self
  refine ⟨t, ?_, u 0, AlgFiltration.mem_powerSeries_ideal.2 fun k ↦
    by simpa [u] using hb k (Z k) (hZ k), hzt⟩
  rw [naiveFiltration_ideal, Ideal.mem_comap, eq_sub_of_add_eq hzt]
  refine sub_mem hz (AlgFiltration.mem_powerSeries_ideal.2 fun k ↦ ?_)
  simpa [u] using hbK k (Z k) (hZ k)

end RightExact

section Glue

variable {D Q' D' K K' : Type*} [CommRing D] [CommRing Q'] [CommRing D'] [CommRing K] [CommRing K']
  [Algebra D D'] [Algebra D K] [Algebra D' K'] [Algebra K K']
  {h' : Q'} {π' : Q' →+* D'} {c' : Q' →+* K'⟦X⟧} {F : AlgFiltration D} {F' : AlgFiltration D'}

variable (K c') in
/-- The ring glued from `Q'` and `K⟦X⟧` along `K'⟦X⟧`: the pairs of an element `x` of `Q'` and a
power series over `K` with image `c' x`. -/
noncomputable abbrev Glue : Subring (Q' × K⟦X⟧) :=
  c'.pullback (PowerSeries.map (algebraMap K K'))

/-- **The naive filtration of the glued ring is the pullback filtration.** Let `D → D'`, `K → K'` be
a commutative square and let `F` map into `F'`. Then the `n`-th step of the naive filtration
consists of the pairs of an element in the `n`-th step of the naive filtration of `Q'` and a power
series in the `n`-th step of the combined filtration of `K⟦X⟧`. -/
theorem naiveFiltration_glue_ideal
    (hD : (algebraMap K K').comp (algebraMap D K) = (algebraMap D' K').comp (algebraMap D D'))
    (hF : ∀ n, F.ideal n ≤ (F'.ideal n).comap (algebraMap D D')) (n : ℕ) :
    (naiveFiltration F (c'.pullbackSnd (PowerSeries.map (algebraMap K K')))).ideal n =
      ((naiveFiltration F' c').ideal n).comap (c'.pullbackFst _) ⊓
        ((F.map (algebraMap D K)).powerSeries.ideal n).comap (c'.pullbackSnd _) := by
  rw [← naiveFiltration_ideal, right_eq_inf]
  exact naiveFiltration_ideal_le_comap hD
    (RingHom.ext fun x ↦ (RingHom.mem_pullback.1 x.property).symm) hF n

namespace IsRationalComparison

variable (H' : IsRationalComparison h' π' c') (E : ExactSquare D D' K K')

variable (K) in
/-- The element `(h', X)` of the glued ring. -/
noncomputable def glueSelf : Glue K c' :=
  ⟨(h', X), RingHom.mem_pullback.2 (by simp [H'.map_self])⟩

@[simp]
theorem coe_glueSelf : (H'.glueSelf K : Q' × K⟦X⟧) = (h', X) := (rfl)

/-- The projection of the glued ring to `D = D' ×_{K'} K`, given by `π'` and the constant
coefficient. -/
noncomputable def glueProj : Glue K c' →+* D :=
  E.lift (π'.comp (c'.pullbackFst _)) (constantCoeff.comp (c'.pullbackSnd _)) <| by
    ext x
    have := congr(constantCoeff $(RingHom.mem_pullback.1 x.property))
    rw [H'.constantCoeff_apply, constantCoeff_map] at this
    exact this

@[simp]
theorem algebraMap_glueProj_left (x : Glue K c') :
    algebraMap D D' (H'.glueProj E x) = π' (x : Q' × K⟦X⟧).1 :=
  E.algebraMap_lift_left _ x

@[simp]
theorem algebraMap_glueProj_right (x : Glue K c') :
    algebraMap D K (H'.glueProj E x) = constantCoeff (x : Q' × K⟦X⟧).2 :=
  E.algebraMap_lift_right _ x

include H' E

/-- Elements of `Fⁿ` lift to the `n`-th step of the filtration of the glued ring. -/
private theorem exists_glueProj_eq [IsPrecomplete (Ideal.span {h'}) Q'] {n : ℕ}
    (hF : F.ideal n ≤ (F'.ideal n).comap (algebraMap D D'))
    (hπ' : ∀ i ≤ n, F'.ideal i ≤ ((naiveFiltration F' c').ideal i).map π')
    (hK : ∀ i ≤ n, ∀ z ∈ (F'.ideal i).map (algebraMap D' K'), ∃ a ∈ F'.ideal i,
      ∃ b ∈ (F.ideal i).map (algebraMap D K), algebraMap D' K' a + algebraMap K K' b = z)
    {d : D} (hd : d ∈ F.ideal n) :
    ∃ x ∈ (naiveFiltration F (c'.pullbackSnd (PowerSeries.map (algebraMap K K')))).ideal n,
      H'.glueProj E x = d := by
  -- lift `d` to `y ∈ Q'`, and correct `y` and the constant series `d` to agree in `K'⟦X⟧`
  obtain ⟨y, hy, hyd⟩ :=
    (Ideal.mem_map_iff_of_surjective π' H'.surjective).1 (hπ' n le_rfl (hF hd))
  obtain ⟨w, hw⟩ := X_dvd_iff.2 (show
      constantCoeff (c' y - C (algebraMap K K' (algebraMap D K d))) = 0 by
    rw [map_sub, H'.constantCoeff_apply, constantCoeff_C, hyd, E.algebraMap_eq, sub_self])
  have hdK : C (algebraMap D K d) ∈ (F.map (algebraMap D K)).powerSeries.ideal n := by
    simpa using Ideal.mem_map_of_mem _ hd
  have hwn : w ∈ (F'.map (algebraMap D' K')).powerSeries.ideal (n - 1) := by
    rw [naiveFiltration_ideal] at hy
    rw [← AlgFiltration.X_mul_mem_powerSeries_ideal_iff, ← hw]
    refine sub_mem hy ?_
    rw [AlgFiltration.C_mem_powerSeries_ideal_iff, ← E.algebraMap_eq]
    simpa using Ideal.mem_map_of_mem (algebraMap D' K') (hF hd)
  obtain ⟨y₁, -, u, hu, rfl⟩ := H'.exists_apply_add_map_eq
    (G := F.map (algebraMap D K)) (fun i hi ↦ hπ' i (hi.trans (n.sub_le 1)))
    (fun i hi ↦ by simpa using hK i (hi.trans (n.sub_le 1))) hwn
  refine ⟨⟨(y - h' * y₁, C (algebraMap D K d) + X * u), RingHom.mem_pullback.2 ?_⟩, ?_, ?_⟩
  · simp only [map_sub, map_add, map_mul, H'.map_self, map_C, map_X]
    linear_combination hw
  · rw [naiveFiltration_ideal]
    exact add_mem hdK (AlgFiltration.X_mul_mem_powerSeries_ideal_iff.2 hu)
  · refine E.injective (Prod.ext ?_ ?_)
    · simp [hyd, H'.proj_self_eq_zero]
    · simp

/-- **The glued ring is a comparison datum for `D`** if `Q'` is `h'`-adically precomplete, with the
element `(h', X)`, the projection `glueProj` and the second projection to `K⟦X⟧`. -/
theorem isRationalComparison_glue [IsPrecomplete (Ideal.span {h'}) Q'] :
    IsRationalComparison (H'.glueSelf K) (H'.glueProj E)
      (c'.pullbackSnd (PowerSeries.map (algebraMap K K'))) where
  surjective d := by
    obtain ⟨x, -, hx⟩ := H'.exists_glueProj_eq E (n := 0) (F := (⊤ : Ideal D).algFiltration)
      (F' := (⊤ : Ideal D').algFiltration) (d := d) (by simp) (by simp [Ideal.map_top])
      (by
        rintro _ hi z -
        obtain rfl := Nat.le_zero.1 hi
        obtain ⟨⟨a, b⟩, hab⟩ := E.surjective z
        exact ⟨a, by simp, -b, by simp [Ideal.map_top], by simpa [sub_eq_add_neg] using hab⟩)
      (by simp)
    exact ⟨x, hx⟩
  ker_eq := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · rw [RingHom.mem_ker] at hx
      obtain ⟨y, hy⟩ : h' ∣ (x : Q' × K⟦X⟧).1 := by
        rw [← Ideal.mem_span_singleton, ← H'.ker_eq, RingHom.mem_ker,
          ← H'.algebraMap_glueProj_left E, hx, map_zero]
      obtain ⟨u, hu⟩ : X ∣ (x : Q' × K⟦X⟧).2 := by
        rw [X_dvd_iff, ← H'.algebraMap_glueProj_right E, hx, map_zero]
      have hyu : c' y = PowerSeries.map (algebraMap K K') u := by
        refine X_mul_cancel ?_
        have := RingHom.mem_pullback.1 x.property
        rwa [hy, hu, map_mul, map_mul, H'.map_self, map_X] at this
      exact Ideal.mem_span_singleton.2
        ⟨⟨(y, u), RingHom.mem_pullback.2 hyu⟩, Subtype.ext (Prod.ext hy hu)⟩
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      refine E.injective (Prod.ext ?_ ?_)
      · simp [H'.proj_self_eq_zero]
      · simp
  map_self := by simp
  constantCoeff_apply x := (H'.algebraMap_glueProj_right E x).symm

omit [Algebra D D'] [Algebra D K] H' E in
/-- **The glued ring recovers `Q'`** modulo every element `s` which becomes invertible in `K⟦X⟧`.
Let `Q'` be `h'`-adically precomplete, and suppose that `K'` is the sum of the images of `D'` and
`K`. Then the projection to `Q'` is an isomorphism modulo `s`. For the arithmetic square `s` can be
any nonzero integer. -/
theorem bijective_quotientMap_pullbackFst (H' : IsRationalComparison h' π' c')
    [IsPrecomplete (Ideal.span {h'}) Q']
    (hK : ∀ z, ∃ a b, algebraMap D' K' a + algebraMap K K' b = z) {s : Glue K c'}
    (hs : IsUnit (s : Q' × K⟦X⟧).2) :
    Function.Bijective (Ideal.quotientMap
      ((Ideal.span {s}).map (c'.pullbackFst (PowerSeries.map (algebraMap K K'))))
      (c'.pullbackFst (PowerSeries.map (algebraMap K K'))) Ideal.le_comap_map) := by
  let _ : Algebra (Glue K c') Q' := (c'.pullbackFst _).toAlgebra
  let _ : Algebra (Glue K c') K⟦X⟧ := (c'.pullbackSnd _).toAlgebra
  let _ : Algebra Q' K'⟦X⟧ := c'.toAlgebra
  -- for these instances the structure maps of the square are the two projections, `c'` and the
  -- coefficient map
  have hfst : algebraMap (Glue K c') Q' = c'.pullbackFst _ := RingHom.algebraMap_toAlgebra _
  have hsnd : algebraMap (Glue K c') K⟦X⟧ = c'.pullbackSnd _ := RingHom.algebraMap_toAlgebra _
  have hc : algebraMap Q' K'⟦X⟧ = c' := RingHom.algebraMap_toAlgebra _
  have hmap : algebraMap K⟦X⟧ K'⟦X⟧ = PowerSeries.map (algebraMap K K') :=
    RingHom.ext (algebraMap_apply'' K')
  have hcomm : (algebraMap Q' K'⟦X⟧).comp (algebraMap (Glue K c') Q') =
      (algebraMap K⟦X⟧ K'⟦X⟧).comp (algebraMap (Glue K c') K⟦X⟧) := by
    rw [hfst, hsnd, hc, hmap, RingHom.pullback_comm_sq]
  have S : ExactSquare (Glue K c') Q' K⟦X⟧ K'⟦X⟧ := by
    refine exactSquare_of_bijective_pullbackLift (hc := hcomm)
      ⟨fun x y hxy ↦ ?_, fun x ↦ ?_⟩ fun z ↦ ?_
    · have hxy := congr(($hxy : Q' × K⟦X⟧))
      exact Subtype.ext (by simpa [hfst, hsnd] using hxy)
    · have hx : c' (x : Q' × K⟦X⟧).1 = PowerSeries.map (algebraMap K K') (x : Q' × K⟦X⟧).2 := by
        rw [← hc, ← hmap]
        exact RingHom.mem_pullback.1 x.property
      exact ⟨⟨x, RingHom.mem_pullback.2 hx⟩, Subtype.ext (by simp [hfst, hsnd])⟩
    · obtain ⟨y, -, u, -, hyu⟩ := H'.exists_apply_add_map_eq (m := 0) (z := z)
        (F' := (⊤ : Ideal D').algFiltration) (G := (⊤ : Ideal K).algFiltration)
        (by simp [Ideal.map_top]) (by simpa [Ideal.map_top] using hK) (by simp)
      exact ⟨(y, -u), by simpa [hc, hmap] using hyu⟩
  rw [← hfst]
  exact S.bijective_quotientMap (by simpa [hsnd] using hs)

/-- **The glued filtration is a `q`-deformation of `F` if the filtration of `Q'` is one of `F'`.**
Let `Q'` be `h'`-adically precomplete. Suppose that `F` is saturated, that it maps into `F'`, and
that `F'ⁱ K'` is the sum of the images of `F'ⁱ` and `Fⁱ K` for all `i`. If the naive filtration of
`Q'` maps onto `F'`, then the naive filtration of the glued ring maps onto `F`. -/
theorem map_naiveFiltration_glue [IsPrecomplete (Ideal.span {h'}) Q']
    (hsat : (F.map (algebraMap D K)).comap (algebraMap D K) = F)
    (hF : ∀ n, F.ideal n ≤ (F'.ideal n).comap (algebraMap D D'))
    (hK : ∀ i, ∀ z ∈ (F'.ideal i).map (algebraMap D' K'), ∃ a ∈ F'.ideal i,
      ∃ b ∈ (F.ideal i).map (algebraMap D K), algebraMap D' K' a + algebraMap K K' b = z)
    (hF' : (naiveFiltration F' c').map π' = F') :
    (naiveFiltration F (c'.pullbackSnd (PowerSeries.map (algebraMap K K')))).map (H'.glueProj E) =
      F := by
  have H := H'.isRationalComparison_glue E
  rw [H.map_naiveFiltration_eq_iff hsat]
  intro n
  rw [H.naiveReduction_surjective_iff hsat]
  intro d hd
  obtain ⟨x, hx, rfl⟩ := H'.exists_glueProj_eq E (hF n)
    (fun i _ ↦ by rw [← AlgFiltration.map_ideal, hF']) (fun i _ ↦ hK i) hd
  exact Ideal.mem_map_of_mem _ hx

end IsRationalComparison

/-- **Gluing trivial deformations gives the trivial deformation**: for an exact square `D → D'`,
`K → K'`, the ring glued from `D'⟦X⟧` and `K⟦X⟧` along `K'⟦X⟧` is `D⟦X⟧`. -/
noncomputable def glueMapEquiv (E : ExactSquare D D' K K') :
    D⟦X⟧ ≃+* Glue K (PowerSeries.map (algebraMap D' K')) :=
  E.powerSeries.equivPullback

@[simp]
theorem coe_glueMapEquiv_apply (E : ExactSquare D D' K K') (f : D⟦X⟧) :
    (glueMapEquiv E f : D'⟦X⟧ × K⟦X⟧) =
      (PowerSeries.map (algebraMap D D') f, PowerSeries.map (algebraMap D K) f) :=
  E.powerSeries.coe_equivPullback_apply f

@[simp]
theorem map_glueMapEquiv_symm_left (E : ExactSquare D D' K K')
    (x : Glue K (PowerSeries.map (algebraMap D' K'))) :
    PowerSeries.map (algebraMap D D') ((glueMapEquiv E).symm x) = (x : D'⟦X⟧ × K⟦X⟧).1 :=
  E.powerSeries.algebraMap_equivPullback_symm_left x

@[simp]
theorem map_glueMapEquiv_symm_right (E : ExactSquare D D' K K')
    (x : Glue K (PowerSeries.map (algebraMap D' K'))) :
    PowerSeries.map (algebraMap D K) ((glueMapEquiv E).symm x) = (x : D'⟦X⟧ × K⟦X⟧).2 :=
  E.powerSeries.algebraMap_equivPullback_symm_right x

/-- `glueMapEquiv` identifies the variable of `D⟦X⟧` with the element `(X, X)` of the glued ring. -/
@[simp]
theorem glueMapEquiv_X (E : ExactSquare D D' K K') :
    glueMapEquiv E X = isRationalComparison_map.glueSelf K :=
  Subtype.ext (by simp)

/-- `glueMapEquiv` identifies the constant coefficient of `D⟦X⟧` with the projection of the glued
ring to `D`. -/
@[simp]
theorem glueProj_glueMapEquiv (E : ExactSquare D D' K K') (f : D⟦X⟧) :
    isRationalComparison_map.glueProj E (glueMapEquiv E f) = constantCoeff f :=
  E.injective (Prod.ext (by simp) (by simp))

/-- Under `glueMapEquiv`, the naive filtration of the glued ring is the combined filtration of
`D⟦X⟧`, for saturated `F`. -/
theorem comap_glueMapEquiv_naiveFiltration (E : ExactSquare D D' K K')
    (hsat : (F.map (algebraMap D K)).comap (algebraMap D K) = F) :
    (naiveFiltration F ((PowerSeries.map (algebraMap D' K')).pullbackSnd
      (PowerSeries.map (algebraMap K K')))).comap (glueMapEquiv E : D⟦X⟧ →+* _) =
        F.powerSeries := by
  rw [← naiveFiltration_map_algebraMap hsat]
  ext n f
  have hf : (PowerSeries.map (algebraMap D' K')).pullbackSnd (PowerSeries.map (algebraMap K K'))
      (glueMapEquiv E f) = PowerSeries.map (algebraMap D K) f :=
    congr(Prod.snd $(coe_glueMapEquiv_apply E f))
  simp [mem_naiveFiltration_ideal, hf]

end Glue

end TauCeti.QHodge
