import NatCertificate

private theorem witnessPoints :
    intSortedPoints (18 * maximumGapScale : ℕ) 21
      (29 * (maximumGapScale / 10) : ℕ) 11174042880 =
      [0, 0, 9311702400, 9311702400, 10010080080, 12803590800, 14898723840, 20485745280, 23046463440, 23279256000, 23977633680, 23977633680, 25141596480, 25141596480, 26771144400, 28866277440, 31426995600, 31426995600, 32358165840, 34453298880, 37945187280] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 18 29 11174042880 = 9311702400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 18 29 0 9311702400 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 18 29 1 9311702400 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 18 29 2 9311702400 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 18 29 3 9311702400 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 18 29 4 9311702400 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 18 29 5 9311702400 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 18 29 6 9311702400 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 18 29 7 9311702400 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 18 29 8 9311702400 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 18 29 9 9311702400 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 18 29 10 9311702400 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 18 29 11 9311702400 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 18 29 12 9311702400 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 18 29 13 9311702400 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 18 29 14 9311702400 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 18 29 15 9311702400 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 18 29 16 9311702400 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 18 29 17 9311702400 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 18 29 18 9311702400 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 18 29 19 9311702400 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 18 29 20 9311702400 = true := by
  decide +kernel

theorem exactSample_18_29 :
    ramseyMaxGap ((18 : ℕ) : ℝ) 21 (((29 : ℕ) : ℝ)/10) =
      ((9311702400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 18 29 (by decide) 9311702400 11174042880 ?_ witnessGap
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
