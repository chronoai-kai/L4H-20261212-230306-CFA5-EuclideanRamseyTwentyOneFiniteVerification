import TableIntervals

def accepted30 : List (ℕ × ℤ) :=
  [(4,14898723840),
  (5,13967553600),
  (145,13967553600),
  (146,14898723840)]

def rejected30_0 : List (ℕ × ℤ) :=
  [(0,0),
  (1,65181916800),
  (2,60526065600),
  (3,16761064320),
  (6,6983776800),
  (7,25839974160),
  (8,19554575040),
  (9,27935107200),
  (10,2327925600),
  (11,16062686640),
  (12,13967553600),
  (13,27003936960),
  (14,27130914720),
  (15,0),
  (16,6518191680),
  (17,2560718160),
  (18,47489682240),
  (19,51214363200),
  (20,0),
  (21,6983776800)]

def rejected30_1 : List (ℕ × ℤ) :=
  [(22,2327925600),
  (23,340235280),
  (24,4190266080),
  (25,0),
  (26,12570798240),
  (27,45775482480),
  (28,9311702400),
  (29,26517188880),
  (30,6983776800),
  (31,21416915520),
  (32,2292111360),
  (33,1396755360),
  (34,51214363200),
  (35,25712996400),
  (36,3392120160),
  (37,20020160160),
  (38,15364308960),
  (39,27935107200),
  (40,0),
  (41,47087586000)]

def rejected30_2 : List (ℕ × ℤ) :=
  [(42,13967553600),
  (43,19321782480),
  (44,24077401920),
  (45,3491888400),
  (46,30263032800),
  (47,1629547920),
  (48,20951330400),
  (49,39807527760),
  (50,11639628000),
  (51,6983776800),
  (52,25141596480),
  (53,22411574640),
  (54,2793510720),
  (55,47934104400),
  (56,18623404800),
  (57,48886437600),
  (58,22813670880),
  (59,4655851200),
  (60,0),
  (61,9544494960)]

def rejected30_3 : List (ℕ × ℤ) :=
  [(62,1862340480),
  (63,20951330400),
  (64,6518191680),
  (65,11639628000),
  (66,2793510720),
  (67,6052606560),
  (68,23025300480),
  (69,1128148560),
  (70,2327925600),
  (71,14898723840),
  (72,12570798240),
  (73,9311702400),
  (74,39574735200),
  (75,0),
  (76,65181916800),
  (77,25607181600),
  (78,19554575040),
  (79,12570798240),
  (80,0),
  (81,1665362160)]

def rejected30_4 : List (ℕ × ℤ) :=
  [(82,11893583520),
  (83,5121436320),
  (84,1396755360),
  (85,23279256000),
  (86,8846117280),
  (87,13967553600),
  (88,26538351840),
  (89,25374389040),
  (90,6983776800),
  (91,2793510720),
  (92,12105213120),
  (93,55870214400),
  (94,16295479200),
  (95,36294476400),
  (96,6983776800),
  (97,12507309360),
  (98,9777287520),
  (99,4190266080),
  (100,0),
  (101,42135453360)]

def rejected30_5 : List (ℕ × ℤ) :=
  [(102,13967553600),
  (103,7216569360),
  (104,4655851200),
  (105,3491888400),
  (106,10841482080),
  (107,15597101520),
  (108,1396755360),
  (109,44759660400),
  (110,2327925600),
  (111,6983776800),
  (112,19554575040),
  (113,14898723840),
  (114,4788875520),
  (115,9205887600),
  (116,53542288800),
  (117,9777287520),
  (118,7485176160),
  (119,10242872640),
  (120,0),
  (121,8401695120)]

def rejected30_6 : List (ℕ × ℤ) :=
  [(122,12570798240),
  (123,52759259280),
  (124,10242872640),
  (125,0),
  (126,5587021440),
  (127,13161733200),
  (128,12105213120),
  (129,8380532160),
  (130,2327925600),
  (131,53542288800),
  (132,40505905440),
  (133,32358165840),
  (134,3259095840),
  (135,0),
  (136,7787969280),
  (137,1862340480),
  (138,20951330400),
  (139,13734761040),
  (140,0),
  (141,6983776800)]

def rejected30_7 : List (ℕ × ℤ) :=
  [(142,465585120),
  (143,2560718160),
  (144,27935107200),
  (147,9777287520),
  (148,44230586400),
  (149,39574735200)]

def rejected30 : List (ℕ × ℤ) := rejected30_0 ++ rejected30_1 ++ rejected30_2 ++ rejected30_3 ++ rejected30_4 ++ rejected30_5 ++ rejected30_6 ++ rejected30_7

theorem checked_keys_30 : (accepted30.map Prod.fst).toFinset ∪
    (rejected30.map Prod.fst).toFinset = Finset.range (5*30) := by
  decide +kernel

theorem period_card_30 : (tablePeriodIntervals 30 accepted30).card = 4 := by
  decide +kernel

theorem admissible_30 : ∀ entry ∈ accepted30, tableEntryAdmissible 30 entry := by
  intro entry member
  simp only [accepted30, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals norm_num [tableEntryAdmissible, maximumGapScale]

private theorem rejection_0 : rejectionChecks 30 rejected30_0 = true := by
  decide +kernel

private theorem rejection_1 : rejectionChecks 30 rejected30_1 = true := by
  decide +kernel

private theorem rejection_2 : rejectionChecks 30 rejected30_2 = true := by
  decide +kernel

private theorem rejection_3 : rejectionChecks 30 rejected30_3 = true := by
  decide +kernel

private theorem rejection_4 : rejectionChecks 30 rejected30_4 = true := by
  decide +kernel

private theorem rejection_5 : rejectionChecks 30 rejected30_5 = true := by
  decide +kernel

private theorem rejection_6 : rejectionChecks 30 rejected30_6 = true := by
  decide +kernel

private theorem rejection_7 : rejectionChecks 30 rejected30_7 = true := by
  decide +kernel

theorem checked_rejections_30 : ∀ entry ∈ rejected30,
    (((30-1)/4 : ℕ) : ℝ) < ramseyMaxGap ((30 : ℕ) : ℝ) 21 ((entry.1 : ℝ)/10) := by
  apply rejected_of_checks 30 (by decide)
  simp only [rejected30, rejectionChecks_append,
    show (rejectionChecks 30 rejected30_0) = true from rejection_0, show (rejectionChecks 30 rejected30_1) = true from rejection_1, show (rejectionChecks 30 rejected30_2) = true from rejection_2, show (rejectionChecks 30 rejected30_3) = true from rejection_3, show (rejectionChecks 30 rejected30_4) = true from rejection_4, show (rejectionChecks 30 rejected30_5) = true from rejection_5, show (rejectionChecks 30 rejected30_6) = true from rejection_6, show (rejectionChecks 30 rejected30_7) = true from rejection_7, Bool.and_true]
