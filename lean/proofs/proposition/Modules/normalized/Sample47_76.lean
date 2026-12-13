import NatCertificate

private theorem witnessPoints :
    intSortedPoints (47 * maximumGapScale : ℕ) 21
      (76 * (maximumGapScale / 10) : ℕ) 66113087040 =
      [0, 15829894080, 15829894080, 25607181600, 25607181600, 50748778080, 50748778080, 60526065600, 60526065600, 80080640640, 80080640640, 86133247200, 86133247200, 89392343040, 89392343040, 92651438880, 92651438880, 102428726400, 102428726400, 108946918080, 108946918080] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 47 76 66113087040 = 25141596480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 47 76 0 25141596480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 47 76 1 25141596480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 47 76 2 25141596480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 47 76 3 25141596480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 47 76 4 25141596480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 47 76 5 25141596480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 47 76 6 25141596480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 47 76 7 25141596480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 47 76 8 25141596480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 47 76 9 25141596480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 47 76 10 25141596480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 47 76 11 25141596480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 47 76 12 25141596480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 47 76 13 25141596480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 47 76 14 25141596480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 47 76 15 25141596480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 47 76 16 25141596480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 47 76 17 25141596480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 47 76 18 25141596480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 47 76 19 25141596480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 47 76 20 25141596480 = true := by
  decide +kernel

theorem exactSample_47_76 :
    ramseyMaxGap ((47 : ℕ) : ℝ) 21 (((76 : ℕ) : ℝ)/10) =
      ((25141596480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 47 76 (by decide) 25141596480 66113087040 ?_ witnessGap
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
