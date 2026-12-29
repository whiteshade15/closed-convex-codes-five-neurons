/-
Théorème M (proposition 4 de la note) : si l'atome d'un mot α est d'intérieur non vide dans une réalisation fermée convexe,
on peut ajouter au code n'importe quel sous-mot σ de α. Relèvement dans E × ℝ au-dessus du cône
‖x - p‖ ≤ t, puis coupe de la pointe t < ε pour les neurones de α \ σ.
-/
import C10Codes.Main

open Set

/-- `C` a une réalisation fermée convexe, en dimension finie, où chaque mot de `A` a un atome
d'intérieur non vide. -/
def FatRealizable (C A : Set (Finset (Fin 5))) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
    (V : Fin 5 → Set E), (∀ i, IsClosed (V i)) ∧ (∀ i, Convex ℝ (V i)) ∧ Realizes V C ∧
      ∀ α ∈ A, (interior {p | word V p = α}).Nonempty

theorem add_subword (C A : Set (Finset (Fin 5))) (h : FatRealizable C A)
    (α σ : Finset (Fin 5)) (hα : α ∈ A) (hσ : σ ⊆ α) : FatRealizable (C ∪ {σ}) A := by
  classical
  obtain ⟨E, _, _, _, V, hc, hconv, hreal, hfat⟩ := h
  obtain ⟨p, hp⟩ := hfat α hα
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  have hat : ∀ x, ‖x - p‖ < ε → word V x = α := by
    intro x hx
    have hx' : x ∈ Metric.ball p ε := by rwa [Metric.mem_ball, dist_eq_norm]
    have : x ∈ {p | word V p = α} := interior_subset (hball hx')
    exact this
  let V' : Fin 5 → Set (E × ℝ) := fun i =>
    {q | q.1 ∈ V i ∧ ‖q.1 - p‖ ≤ q.2 ∧ (i ∈ α \ σ → ε ≤ q.2)}
  have hmem : ∀ i q, q ∈ V' i ↔ q.1 ∈ V i ∧ ‖q.1 - p‖ ≤ q.2 ∧ (i ∈ α \ σ → ε ≤ q.2) :=
    fun _ _ => Iff.rfl
  -- mots des points du relèvement
  have whigh : ∀ q : E × ℝ, ‖q.1 - p‖ ≤ q.2 → ε ≤ q.2 → word V' q = word V q.1 := by
    intro q h1 h2; ext i; rw [mem_word, mem_word, hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, h1, fun _ => h2⟩⟩
  have wlow : ∀ q : E × ℝ, ‖q.1 - p‖ ≤ q.2 → q.2 < ε → word V' q = σ := by
    intro q h1 h2; ext i
    have ha : i ∈ α ↔ q.1 ∈ V i := by rw [← hat q.1 (lt_of_le_of_lt h1 h2), mem_word]
    rw [mem_word, hmem, ← ha]
    constructor
    · rintro ⟨hiα, _, h3⟩
      by_contra hn
      exact absurd (h3 (Finset.mem_sdiff.mpr ⟨hiα, hn⟩)) (not_le.mpr h2)
    · intro hi
      exact ⟨hσ hi, h1, fun hd => absurd hi (Finset.mem_sdiff.mp hd).2⟩
  have wout : ∀ q : E × ℝ, ¬ ‖q.1 - p‖ ≤ q.2 → word V' q = ∅ := by
    intro q h1; ext i; rw [mem_word, hmem]
    simp [h1]
  refine ⟨E × ℝ, inferInstance, inferInstance, inferInstance, V', ?_, ?_, ?_, ?_⟩
  · -- fermés
    intro i
    have e : V' i = {q | q.1 ∈ V i} ∩ ({q | ‖q.1 - p‖ ≤ q.2} ∩ {q | i ∈ α \ σ → ε ≤ q.2}) := by
      ext q; exact Iff.rfl
    rw [e]
    refine ((hc i).preimage continuous_fst).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter ?_)
    by_cases hi : i ∈ α \ σ
    · simp only [hi, true_imp_iff]; exact isClosed_le continuous_const continuous_snd
    · simp only [hi, false_imp_iff, Set.ofPred_true]; exact isClosed_univ
  · -- convexes
    intro i x hx y hy a b ha hb hab
    obtain ⟨x1, x2, x3⟩ := hx
    obtain ⟨y1, y2, y3⟩ := hy
    refine ⟨hconv i x1 y1 ha hb hab, ?_, ?_⟩
    · have e : (a • x + b • y).1 - p = a • (x.1 - p) + b • (y.1 - p) := by
        have : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
        simp only [Prod.fst_add, Prod.smul_fst, smul_sub]
        nth_rewrite 1 [this]; abel
      rw [e]
      calc ‖a • (x.1 - p) + b • (y.1 - p)‖ ≤ ‖a • (x.1 - p)‖ + ‖b • (y.1 - p)‖ := norm_add_le _ _
        _ = a * ‖x.1 - p‖ + b * ‖y.1 - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * x.2 + b * y.2 := by gcongr
        _ = (a • x + b • y).2 := by simp
    · intro hi
      have h1 := mul_le_mul_of_nonneg_left (x3 hi) ha
      have h2 := mul_le_mul_of_nonneg_left (y3 hi) hb
      have e : (a • x + b • y).2 = a * x.2 + b * y.2 := by simp
      rw [e]
      have : ε = a * ε + b * ε := by rw [← add_mul, hab, one_mul]
      linarith
  · -- le code
    intro c hcne
    constructor
    · rintro (hcC | hcσ)
      · obtain ⟨x, hx⟩ := (hreal c hcne).mp hcC
        refine ⟨(x, max ‖x - p‖ ε), ?_⟩
        rw [whigh _ (le_max_left _ _) (le_max_right _ _)]; exact hx
      · refine ⟨(p, 0), ?_⟩
        rw [wlow _ (by simp) hε]; exact hcσ.symm
    · rintro ⟨q, hq⟩
      by_cases h1 : ‖q.1 - p‖ ≤ q.2
      · by_cases h2 : ε ≤ q.2
        · left; exact (hreal c hcne).mpr ⟨q.1, by rw [← whigh q h1 h2]; exact hq⟩
        · right; rw [wlow q h1 (not_le.mp h2)] at hq; exact hq.symm
      · rw [wout q h1] at hq; subst hq; exact absurd hcne (by simp)
  · -- les atomes d'intérieur non vide le restent
    intro β hβ
    obtain ⟨x, hx⟩ := hfat β hβ
    refine ⟨(x, ‖x - p‖ + ε + 1), ?_⟩
    rw [mem_interior]
    refine ⟨{q | q.1 ∈ interior {z | word V z = β}} ∩ ({q | ‖q.1 - p‖ < q.2} ∩ {q | ε < q.2}),
      ?_, ?_, ?_⟩
    · rintro q ⟨h1, h2, h3⟩
      have : q.1 ∈ {z | word V z = β} := interior_subset h1
      change word V' q = β
      rw [whigh q (le_of_lt h2) (le_of_lt h3)]; exact this
    · exact (isOpen_interior.preimage continuous_fst).inter
        ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt continuous_const continuous_snd))
    · have := norm_nonneg (x - p)
      exact ⟨hx, by change ‖x - p‖ < _; linarith, by change ε < _; linarith⟩

/-- Corollaire M : on peut ajouter toute famille de mots contenus chacun dans un mot de `A`. -/
theorem add_subwords (C A : Set (Finset (Fin 5))) (h : FatRealizable C A)
    (S : Finset (Finset (Fin 5))) (hS : ∀ σ ∈ S, ∃ α ∈ A, σ ⊆ α) :
    FatRealizable (C ∪ ↑S) A := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | insert σ S _ ih =>
    obtain ⟨α, hα, hσ⟩ := hS σ (Finset.mem_insert_self _ _)
    have := add_subword _ A (ih fun τ hτ => hS τ (Finset.mem_insert_of_mem hτ)) α σ hα hσ
    have e : C ∪ ↑(insert σ S) = (C ∪ ↑S) ∪ {σ} := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm {σ}, Set.union_assoc]
    rw [e]; exact this
