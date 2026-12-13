import NatCertificate

private theorem witnessPoints :
    intSortedPoints (49 * maximumGapScale : ℕ) 21
      (78 * (maximumGapScale / 10) : ℕ) 93117024000 =
      [0, 0, 2793510720, 2793510720, 13501968480, 13501968480, 21416915520, 21416915520, 32125373280, 32125373280, 42368245920, 42368245920, 55404629280, 55404629280, 83339736480, 83339736480, 86598832320, 86598832320, 104756652000, 107084577600, 107084577600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 49 78 93117024000 = 27935107200 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 49 78 0 27935107200 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 49 78 1 27935107200 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 49 78 2 27935107200 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 49 78 3 27935107200 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 49 78 4 27935107200 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 49 78 5 27935107200 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 49 78 6 27935107200 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 49 78 7 27935107200 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 49 78 8 27935107200 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 49 78 9 27935107200 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 49 78 10 27935107200 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 49 78 11 27935107200 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 49 78 12 27935107200 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 49 78 13 27935107200 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 49 78 14 27935107200 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 49 78 15 27935107200 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 49 78 16 27935107200 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 49 78 17 27935107200 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 49 78 18 27935107200 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 49 78 19 27935107200 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 49 78 20 27935107200 = true := by
  decide +kernel

theorem exactSample_49_78 :
    ramseyMaxGap ((49 : ℕ) : ℝ) 21 (((78 : ℕ) : ℝ)/10) =
      ((27935107200 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 49 78 (by decide) 27935107200 93117024000 ?_ witnessGap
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
