import NatCertificate

private theorem witnessPoints :
    intSortedPoints (62 * maximumGapScale : ℕ) 21
      (151 * (maximumGapScale / 10) : ℕ) 18623404800 =
      [0, 0, 16062686640, 16062686640, 23512048560, 23512048560, 38410772400, 38410772400, 51214363200, 54939044160, 54939044160, 60758858160, 60758858160, 66113087040, 66113087040, 84736491840, 84736491840, 90556305840, 90556305840, 110809258560, 110809258560] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 62 151 18623404800 = 33522128640 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 62 151 0 33522128640 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 62 151 1 33522128640 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 62 151 2 33522128640 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 62 151 3 33522128640 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 62 151 4 33522128640 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 62 151 5 33522128640 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 62 151 6 33522128640 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 62 151 7 33522128640 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 62 151 8 33522128640 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 62 151 9 33522128640 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 62 151 10 33522128640 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 62 151 11 33522128640 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 62 151 12 33522128640 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 62 151 13 33522128640 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 62 151 14 33522128640 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 62 151 15 33522128640 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 62 151 16 33522128640 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 62 151 17 33522128640 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 62 151 18 33522128640 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 62 151 19 33522128640 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 62 151 20 33522128640 = true := by
  decide +kernel

theorem exactSample_62_151 :
    ramseyMaxGap ((62 : ℕ) : ℝ) 21 (((151 : ℕ) : ℝ)/10) =
      ((33522128640 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 62 151 (by decide) 33522128640 18623404800 ?_ witnessGap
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
