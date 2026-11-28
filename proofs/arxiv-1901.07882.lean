import OMAStatements.S_arxiv_1901_07882

/-! Counterexample `a = 6`. Since `n ≥ 1`, the first two terms `p` and `q` occur in the sum, and all
terms are natural numbers, so the sum is at least `p + q`. An odd prime is at least `3`, and
`q > p` with both odd gives `q ≥ p + 2 ≥ 5`, so the sum is at least `8 > 6`. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1901_07882.main) := by
  intro h
  obtain ⟨n, p, q, hn, hp, hq, hpo, hqo, hpq, hsum⟩ := h 6 (by norm_num)
  have h2 : (2 : ℕ) ≤ 2 * n := by omega
  have hsub : Finset.range 2 ⊆ Finset.range (2 * n) := Finset.range_subset_range.mpr h2
  have hle : ∑ k ∈ Finset.range 2, (k * (q - p) + p) ≤
      ∑ k ∈ Finset.range (2 * n), (k * (q - p) + p) :=
    Finset.sum_le_sum_of_subset hsub
  have h01 : ∑ k ∈ Finset.range 2, (k * (q - p) + p) = p + ((q - p) + p) := by
    simp [Finset.sum_range_succ]
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    rcases hpo with ⟨m, rfl⟩
    omega
  have hq5 : p + 2 ≤ q := by
    rcases hpo with ⟨m, rfl⟩
    rcases hqo with ⟨l, rfl⟩
    omega
  omega
