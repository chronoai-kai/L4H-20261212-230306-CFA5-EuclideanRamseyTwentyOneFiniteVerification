import NatCertificate

private theorem witnessPoints :
    intSortedPoints (53 * maximumGapScale : ℕ) 21
      (20 * (maximumGapScale / 10) : ℕ) 25607181600 =
      [0, 2327925600, 2327925600, 4655851200, 4655851200, 9311702400, 9311702400, 18623404800, 18623404800, 48886437600, 48886437600, 53542288800, 53542288800, 69837768000, 69837768000, 86133247200, 86133247200, 93117024000, 93117024000, 114068354400, 114068354400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 53 20 25607181600 = 30263032800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 53 20 0 30263032800 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 53 20 1 30263032800 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 53 20 2 30263032800 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 53 20 3 30263032800 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 53 20 4 30263032800 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 53 20 5 30263032800 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 53 20 6 30263032800 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 53 20 7 30263032800 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 53 20 8 30263032800 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 53 20 9 30263032800 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 53 20 10 30263032800 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 53 20 11 30263032800 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 53 20 12 30263032800 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 53 20 13 30263032800 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 53 20 14 30263032800 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 53 20 15 30263032800 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 53 20 16 30263032800 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 53 20 17 30263032800 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 53 20 18 30263032800 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 53 20 19 30263032800 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 53 20 20 30263032800 = true := by
  decide +kernel

theorem exactSample_53_20 :
    ramseyMaxGap ((53 : ℕ) : ℝ) 21 (((20 : ℕ) : ℝ)/10) =
      ((30263032800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 53 20 (by decide) 30263032800 25607181600 ?_ witnessGap
  intro column
  fin_cases column
  · exact cover_0
  · exact cover_1
  · exact cover_2
  · exact cover_3
  · exact cover_4
  · exact cover_5
  · exact cover_6
  · exact cover_7
  · exact cover_8
  · exact cover_9
  · exact cover_10
  · exact cover_11
  · exact cover_12
  · exact cover_13
  · exact cover_14
  · exact cover_15
  · exact cover_16
  · exact cover_17
  · exact cover_18
  · exact cover_19
  · exact cover_20
