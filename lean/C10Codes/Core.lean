/-
Lemme 3 de la note : lemme central des exclusions (codes fermés convexes à cinq neurones).
Un seul énoncé abstrait sur cinq fermés U, W, M, N, R d'un espace normé réel, les quatre premiers convexes.
Preuve : séparation de U ∩ W (restreint à un compact) et de M par une forme linéaire,
puis deux marches le long de segments.
-/
import Mathlib

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem core_exclusion (U W M N R : Set E)
    (hUc : IsClosed U) (hWc : IsClosed W) (hMc : IsClosed M) (hNc : IsClosed N) (hRc : IsClosed R)
    (hU : Convex ℝ U) (hW : Convex ℝ W) (hM : Convex ℝ M) (hN : Convex ℝ N)
    (hUW : (U ∩ W).Nonempty) (hRUM : (R ∩ U ∩ M).Nonempty) (hWNM : (W ∩ N ∩ M).Nonempty)
    (eUWM : ∀ z, z ∈ U → z ∈ W → z ∈ M → False)
    (eUWR : ∀ z, z ∈ U → z ∈ W → z ∈ R → False)
    (eUNM : ∀ z, z ∈ U → z ∈ N → z ∈ M → False)
    (eWNR : ∀ z, z ∈ W → z ∈ N → z ∈ R → False)
    (eRNM : ∀ z, z ∈ R → z ∈ N → z ∈ M → False)
    (noU : ∀ z ∈ U, z ∈ R ∨ z ∈ W ∨ z ∈ N ∨ z ∈ M)
    (noN : ∀ z ∈ N, z ∈ R ∨ z ∈ W ∨ z ∈ U ∨ z ∈ M) : False := by
  obtain ⟨p, hpU, hpW⟩ := hUW
  obtain ⟨x, ⟨hxR, hxU⟩, hxM⟩ := hRUM
  obtain ⟨x', ⟨hx'W, hx'N⟩, hx'M⟩ := hWNM
  set K : Set E := convexHull ℝ ({p, x, x'} : Set E) with hK
  have hKcomp : IsCompact K := Set.Finite.isCompact_convexHull ℝ (Set.toFinite _)
  have hKconv : Convex ℝ K := convex_convexHull ℝ _
  have hpK : p ∈ K := subset_convexHull ℝ _ (by simp)
  have hxK : x ∈ K := subset_convexHull ℝ _ (by simp)
  have hx'K : x' ∈ K := subset_convexHull ℝ _ (by simp)
  have hScomp : IsCompact ((U ∩ W) ∩ K) := hKcomp.inter_left (hUc.inter hWc)
  have hSconv : Convex ℝ ((U ∩ W) ∩ K) := (hU.inter hW).inter hKconv
  have hSne : ((U ∩ W) ∩ K).Nonempty := ⟨p, ⟨hpU, hpW⟩, hpK⟩
  have hdisj : Disjoint ((U ∩ W) ∩ K) M :=
    Set.disjoint_left.mpr (fun z hz hzM => eUWM z hz.1.1 hz.1.2 hzM)
  obtain ⟨f, u, v, hfS, huv, hfM⟩ :=
    geometric_hahn_banach_compact_closed hSconv hScomp hM hMc hdisj
  obtain ⟨a, haS, hmax⟩ := hScomp.exists_isMaxOn hSne f.continuous.continuousOn
  obtain ⟨⟨haU, haW⟩, haK⟩ := haS
  have key : ∀ z ∈ K, f a < f z → z ∈ U → z ∈ W → False := fun z hzK h hzU hzW =>
    absurd (hmax ⟨⟨hzU, hzW⟩, hzK⟩) (not_le.mpr h)
  have fx : f a < f x := (hfS a ⟨⟨haU, haW⟩, haK⟩).trans (huv.trans (hfM x hxM))
  have fx' : f a < f x' := (hfS a ⟨⟨haU, haW⟩, haK⟩).trans (huv.trans (hfM x' hx'M))
  -- première marche : de a vers x, dans U
  set γ : ℝ → E := fun s => a + s • (x - a) with hγ
  have γcont : Continuous γ := by rw [hγ]; fun_prop
  have γU : ∀ s, 0 ≤ s → s ≤ 1 → γ s ∈ U := fun s h0 h1 => hU.add_smul_sub_mem haU hxU ⟨h0, h1⟩
  have γK : ∀ s, 0 ≤ s → s ≤ 1 → γ s ∈ K := fun s h0 h1 => hKconv.add_smul_sub_mem haK hxK ⟨h0, h1⟩
  have fγ : ∀ s, f (γ s) = f a + s * (f x - f a) := by
    intro s; simp [hγ, map_add, map_smul, map_sub]
  have γW : ∀ s, 0 < s → s ≤ 1 → γ s ∉ W := by
    intro s h0 h1 hW'
    refine key (γ s) (γK s h0.le h1) ?_ (γU s h0.le h1) hW'
    rw [fγ]; nlinarith
  have γ0 : γ 0 = a := by simp [hγ]
  have γ1 : γ 1 = x := by simp [hγ]
  have hopen : IsOpen (γ ⁻¹' (R ∪ M)ᶜ) := (hRc.union hMc).isOpen_compl.preimage γcont
  -- près de a, on est dans N
  have h0mem : (0 : ℝ) ∈ γ ⁻¹' (R ∪ M)ᶜ := by
    simp only [mem_preimage, γ0, mem_compl_iff, mem_union, not_or]
    exact ⟨fun h => eUWR a haU haW h, fun h => eUWM a haU haW h⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  set s0 : ℝ := min (ε / 2) 1 with hs0
  have hs0pos : 0 < s0 := lt_min (by linarith) one_pos
  have hs0le : s0 ≤ 1 := min_le_right _ _
  have hs0N : γ s0 ∈ N := by
    have hmem : s0 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hnot := hball hmem
    simp only [mem_preimage, mem_compl_iff, mem_union, not_or] at hnot
    rcases noU (γ s0) (γU s0 hs0pos.le hs0le) with h | h | h | h
    · exact absurd h hnot.1
    · exact absurd h (γW s0 hs0pos hs0le)
    · exact h
    · exact absurd h hnot.2
  set A : Set ℝ := Icc 0 1 ∩ γ ⁻¹' N with hA
  have hAclosed : IsClosed A := isClosed_Icc.inter (hNc.preimage γcont)
  have hAne : A.Nonempty := ⟨s0, ⟨hs0pos.le, hs0le⟩, hs0N⟩
  have hAbdd : BddAbove A := ⟨1, fun s hs => hs.1.2⟩
  have hsA : sSup A ∈ A := hAclosed.csSup_mem hAne hAbdd
  set σ : ℝ := sSup A with hσ
  have hσpos : 0 < σ := lt_of_lt_of_le hs0pos (le_csSup hAbdd ⟨⟨hs0pos.le, hs0le⟩, hs0N⟩)
  have hσle : σ ≤ 1 := hsA.1.2
  have hσN : γ σ ∈ N := hsA.2
  have hσU : γ σ ∈ U := γU σ hσpos.le hσle
  have hσlt : σ < 1 := by
    rcases lt_or_eq_of_le hσle with h | h
    · exact h
    · exfalso; rw [h, γ1] at hσN; exact eUNM x hxU hσN hxM
  have hyM : γ σ ∉ M := fun h => eUNM _ hσU hσN h
  have hyR : γ σ ∈ R := by
    by_contra hnR
    have hmem : σ ∈ γ ⁻¹' (R ∪ M)ᶜ := by
      simp only [mem_preimage, mem_compl_iff, mem_union, not_or]; exact ⟨hnR, hyM⟩
    obtain ⟨δ, hδ, hball'⟩ := Metric.isOpen_iff.mp hopen σ hmem
    set s1 : ℝ := min (σ + δ / 2) 1 with hs1
    have hs1gt : σ < s1 := lt_min (by linarith) hσlt
    have hs1le : s1 ≤ 1 := min_le_right _ _
    have hs1pos : 0 < s1 := hσpos.trans hs1gt
    have hmem1 : s1 ∈ Metric.ball σ δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have : s1 ≤ σ + δ / 2 := min_le_left _ _
      linarith
    have hnot := hball' hmem1
    simp only [mem_preimage, mem_compl_iff, mem_union, not_or] at hnot
    have hs1N : γ s1 ∈ N := by
      rcases noU (γ s1) (γU s1 hs1pos.le hs1le) with h | h | h | h
      · exact absurd h hnot.1
      · exact absurd h (γW s1 hs1pos hs1le)
      · exact h
      · exact absurd h hnot.2
    have : s1 ≤ σ := le_csSup hAbdd ⟨⟨hs1pos.le, hs1le⟩, hs1N⟩
    linarith
  have fy : f a < f (γ σ) := by rw [fγ]; nlinarith
  -- seconde marche : de y = γ σ vers x', dans N
  set y : E := γ σ with hy
  have hyK : y ∈ K := γK σ hσpos.le hσle
  set η : ℝ → E := fun t => y + t • (x' - y) with hη
  have ηcont : Continuous η := by rw [hη]; fun_prop
  have ηN : ∀ t, 0 ≤ t → t ≤ 1 → η t ∈ N := fun t h0 h1 => hN.add_smul_sub_mem hσN hx'N ⟨h0, h1⟩
  have ηK : ∀ t, 0 ≤ t → t ≤ 1 → η t ∈ K := fun t h0 h1 => hKconv.add_smul_sub_mem hyK hx'K ⟨h0, h1⟩
  have fη : ∀ t, f (η t) = f y + t * (f x' - f y) := by
    intro t; simp [hη, map_add, map_smul, map_sub]
  have fηgt : ∀ t, 0 ≤ t → t ≤ 1 → f a < f (η t) := by
    intro t h0 h1; rw [fη]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr fy).le, mul_nonneg h0 (sub_pos.mpr fx').le]
  have η0 : η 0 = y := by simp [hη]
  have η1 : η 1 = x' := by simp [hη]
  have hc1 : IsClosed (η ⁻¹' (R ∪ U)) := (hRc.union hUc).preimage ηcont
  have hc2 : IsClosed (η ⁻¹' (W ∪ M)) := (hWc.union hMc).preimage ηcont
  have hcover : Icc (0 : ℝ) 1 ⊆ η ⁻¹' (R ∪ U) ∪ η ⁻¹' (W ∪ M) := by
    intro t ht
    rcases noN (η t) (ηN t ht.1 ht.2) with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have hne1 : (Icc (0 : ℝ) 1 ∩ η ⁻¹' (R ∪ U)).Nonempty :=
    ⟨0, ⟨le_refl _, zero_le_one⟩, by simp only [mem_preimage, η0]; exact Or.inl hyR⟩
  have hne2 : (Icc (0 : ℝ) 1 ∩ η ⁻¹' (W ∪ M)).Nonempty :=
    ⟨1, ⟨zero_le_one, le_refl _⟩, by simp only [mem_preimage, η1]; exact Or.inl hx'W⟩
  obtain ⟨t, ht, h1, h2⟩ :=
    isPreconnected_closed_iff.mp isPreconnected_Icc _ _ hc1 hc2 hcover hne1 hne2
  have hzN := ηN t ht.1 ht.2
  rcases h1 with hR | hU' <;> rcases h2 with hW' | hM'
  · exact eWNR _ hW' hzN hR
  · exact eRNM _ hR hzN hM'
  · exact key _ (ηK t ht.1 ht.2) (fηgt t ht.1 ht.2) hU' hW'
  · exact eUNM _ hU' hzN hM'
