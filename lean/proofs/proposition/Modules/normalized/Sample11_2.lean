import NatCertificate

private theorem witnessPoints :
    intSortedPoints (11 * maximumGapScale : ℕ) 21
      (2 * (maximumGapScale / 10) : ℕ) 14898723840 =
      [0, 931170240, 931170240, 2327925600, 2327925600, 4655851200, 4655851200, 7449361920, 7449361920, 9311702400, 9311702400, 9777287520, 9777287520, 10242872640, 10242872640, 10242872640, 16295479200, 16295479200, 19554575040, 21882500640, 21882500640] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 11 2 14898723840 = 6052606560 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 11 2 0 6052606560 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 11 2 1 6052606560 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 11 2 2 6052606560 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 11 2 3 6052606560 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 11 2 4 6052606560 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 11 2 5 6052606560 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 11 2 6 6052606560 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 11 2 7 6052606560 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 11 2 8 6052606560 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 11 2 9 6052606560 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 11 2 10 6052606560 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 11 2 11 6052606560 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 11 2 12 6052606560 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 11 2 13 6052606560 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 11 2 14 6052606560 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 11 2 15 6052606560 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 11 2 16 6052606560 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 11 2 17 6052606560 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 11 2 18 6052606560 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 11 2 19 6052606560 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 11 2 20 6052606560 = true := by
  decide +kernel

theorem exactSample_11_2 :
    ramseyMaxGap ((11 : ℕ) : ℝ) 21 (((2 : ℕ) : ℝ)/10) =
      ((6052606560 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 11 2 (by decide) 6052606560 14898723840 ?_ witnessGap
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
