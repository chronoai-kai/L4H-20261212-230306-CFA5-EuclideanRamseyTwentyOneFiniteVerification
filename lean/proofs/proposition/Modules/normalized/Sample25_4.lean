import NatCertificate

private theorem witnessPoints :
    intSortedPoints (25 * maximumGapScale : ℕ) 21
      (4 * (maximumGapScale / 10) : ℕ) 10475665200 =
      [0, 0, 1396755360, 1396755360, 4888643760, 4888643760, 18390612240, 18390612240, 20020160160, 20020160160, 31194203040, 31194203040, 33522128640, 33522128640, 34918884000, 40738698000, 40738698000, 46791304560, 46791304560, 55637421840, 55637421840] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 25 4 10475665200 = 13501968480 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : natColumnCheck 25 4 0 13501968480 = true := by
  decide +kernel

private theorem cover_1 : natColumnCheck 25 4 1 13501968480 = true := by
  decide +kernel

private theorem cover_2 : natColumnCheck 25 4 2 13501968480 = true := by
  decide +kernel

private theorem cover_3 : natColumnCheck 25 4 3 13501968480 = true := by
  decide +kernel

private theorem cover_4 : natColumnCheck 25 4 4 13501968480 = true := by
  decide +kernel

private theorem cover_5 : natColumnCheck 25 4 5 13501968480 = true := by
  decide +kernel

private theorem cover_6 : natColumnCheck 25 4 6 13501968480 = true := by
  decide +kernel

private theorem cover_7 : natColumnCheck 25 4 7 13501968480 = true := by
  decide +kernel

private theorem cover_8 : natColumnCheck 25 4 8 13501968480 = true := by
  decide +kernel

private theorem cover_9 : natColumnCheck 25 4 9 13501968480 = true := by
  decide +kernel

private theorem cover_10 : natColumnCheck 25 4 10 13501968480 = true := by
  decide +kernel

private theorem cover_11 : natColumnCheck 25 4 11 13501968480 = true := by
  decide +kernel

private theorem cover_12 : natColumnCheck 25 4 12 13501968480 = true := by
  decide +kernel

private theorem cover_13 : natColumnCheck 25 4 13 13501968480 = true := by
  decide +kernel

private theorem cover_14 : natColumnCheck 25 4 14 13501968480 = true := by
  decide +kernel

private theorem cover_15 : natColumnCheck 25 4 15 13501968480 = true := by
  decide +kernel

private theorem cover_16 : natColumnCheck 25 4 16 13501968480 = true := by
  decide +kernel

private theorem cover_17 : natColumnCheck 25 4 17 13501968480 = true := by
  decide +kernel

private theorem cover_18 : natColumnCheck 25 4 18 13501968480 = true := by
  decide +kernel

private theorem cover_19 : natColumnCheck 25 4 19 13501968480 = true := by
  decide +kernel

private theorem cover_20 : natColumnCheck 25 4 20 13501968480 = true := by
  decide +kernel

theorem exactSample_25_4 :
    ramseyMaxGap ((25 : ℕ) : ℝ) 21 (((4 : ℕ) : ℝ)/10) =
      ((13501968480 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_natChecks 25 4 (by decide) 13501968480 10475665200 ?_ witnessGap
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
