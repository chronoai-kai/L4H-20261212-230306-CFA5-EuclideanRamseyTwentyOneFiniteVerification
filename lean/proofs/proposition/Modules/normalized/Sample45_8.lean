import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 465585120 (.node 166280400 (.node 116396280 (.leaf 0) (.leaf 133024320)) (.node 232792560 (.leaf 199536480) (.leaf 301260960))) (.node 1058148000 (.node 634888800 (.leaf 573027840) (.leaf 931170240)) (.node 1181869920 (.leaf 1134863730) (.leaf 1396755360))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2327925600 (.node 1995364800 (.node 1790712000 (.leaf 1629547920) (.leaf 1928852640)) (.node 2061876960 (.leaf 2036934900) (.leaf 2128389120))) (.node 2793510720 (.node 2677114440 (.leaf 2560718160) (.leaf 2708858880)) (.node 3132118080 (.leaf 2939006070) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1588466880 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3957473520 (.node 3841077240 (.node 3491888400 (.leaf 3259095840) (.leaf 3724680960)) (.node 3890961360 (.leaf 3857705280) (.leaf 3924217440))) (.node 4359569760 (.node 4190266080 (.leaf 4025941920) (.leaf 4297708800)) (.node 4782828960 (.leaf 4655851200) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 5720045760 (.node 5313147840 (.node 4998913920 (.leaf 4906550880) (.leaf 5121436320)) (.node 5515392960 (.leaf 5354228880) (.leaf 5587021440))) (.node 5878012140 (.node 5786557920 (.leaf 5761615860) (.leaf 5853070080)) (.node 6124235040 (.leaf 6052606560) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 4859544690 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 3210086880 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 7449361920 (.node 6518191680 (.node 6433539840 (.leaf 6401795400) (.leaf 6463416960)) (.node 6983776800 (.leaf 6856799040) (.leaf 7216569360))) (.node 7682154480 (.node 7615642320 (.leaf 7565758200) (.leaf 7648898400)) (.node 7914947040 (.leaf 7750622880) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 8962513560 (.node 8584225650 (.node 8380532160 (.leaf 8084250720) (.leaf 8507509920)) (.node 8723594880 (.leaf 8631231840) (.leaf 8846117280))) (.node 9444726720 (.node 9240073920 (.leaf 9078909840) (.leaf 9311702400)) (.node 9511238880 (.leaf 9486296820) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 8022389760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 10242872640 (.node 9893683800 (.node 9777287520 (.leaf 9602693100) (.leaf 9848916000)) (.node 10158220800 (.leaf 10126476360) (.leaf 10188097920))) (.node 11174042880 (.node 10581480000 (.leaf 10512421920) (.leaf 10708457760)) (.node 11340323280 (.leaf 11290439160) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 12308906610 (.node 11523231720 (.node 11440091520 (.leaf 11406835440) (.leaf 11475303840)) (.node 12105213120 (.leaf 11639628000) (.leaf 12232190880))) (.node 12655450080 (.node 12570798240 (.leaf 12355912800) (.leaf 12625572960)) (.node 12803590800 (.leaf 12687194520) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 11373579360 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 9577751040 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 6285399120 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 13501968480 (.node 13235919840 (.node 13169407680 (.leaf 13036383360) (.leaf 13210977780)) (.node 13327374060 (.leaf 13302432000) (.leaf 13368944160))) (.node 13912778880 (.node 13851157320 (.leaf 13573596960) (.leaf 13882901760)) (.node 14182439040 (.leaf 13967553600) (.leaf 14229445230))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 30495825360 (.node 15015120120 (.node 14433138720 (.leaf 14306160960) (.leaf 14898723840)) (.node 15131516400 (.leaf 15098260320) (.leaf 30298847040))) (.node 31048707690 (.node 30777626880 (.leaf 30728617920) (.leaf 30845014200)) (.node 31194203040 (.leaf 31112040960) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 14237102880 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 31992348960 (.node 31702114080 (.node 31426995600 (.leaf 31310599320) (.leaf 31659788160)) (.node 31925836800 (.leaf 31859324640) (.leaf 31950778860))) (.node 32197001760 (.node 32067175140 (.leaf 32058861120) (.leaf 32125373280)) (.node 32399246880 (.leaf 32358165840) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 33754921200 (.node 33056543520 (.node 32805843840 (.leaf 32590958400) (.leaf 32929565760)) (.node 33414685920 (.leaf 33352824960) (.leaf 33522128640))) (.node 33871317480 (.node 33821433360 (.leaf 33788177280) (.leaf 33854689440)) (.node 33987713760 (.leaf 33887945520) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 32566453920 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 31278854880 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 35151676560 (.node 34836721920 (.node 34686091440 (.leaf 34453298880) (.leaf 34773388650)) (.node 35003535840 (.leaf 34918884000) (.leaf 35035280280))) (.node 35675459820 (.node 35426795040 (.leaf 35384469120) (.leaf 35650517760)) (.node 35783542080 (.leaf 35717029920) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 36781224480 (.node 36291134880 (.node 36082846800 (.leaf 35850054240) (.leaf 36123927840)) (.node 36530524800 (.leaf 36315639360) (.leaf 36654246720))) (.node 37274196960 (.node 37139366880 (.leaf 37077505920) (.leaf 37246809600)) (.node 37546114320 (.leaf 37479602160) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 35791856100 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 38410772400 (.node 37748208960 (.node 37612626480 (.leaf 37595998440) (.leaf 37712394720)) (.node 38177979840 (.leaf 38079961920) (.leaf 38357051040))) (.node 38728216800 (.node 38561402880 (.leaf 38498069610) (.leaf 38643564960)) (.node 38876357520 (.leaf 38759961240) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 39807527760 (.node 39441710880 (.node 39375198720 (.leaf 39151476000) (.leaf 39400140780)) (.node 39516537060 (.leaf 39508223040) (.leaf 39574735200))) (.node 40505905440 (.node 40255205760 (.leaf 40040320320) (.leaf 40418608230)) (.node 40864047840 (.leaf 40802186880) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 39109150080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 37579370400 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 34023528000 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 12964754880 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 41370563520 (.node 41270795280 (.node 41204283120 (.leaf 40998877920) (.leaf 41225446080)) (.node 41320679400 (.leaf 41304051360) (.leaf 41337307440))) (.node 41902660800 (.node 41472889920 (.leaf 41437075680) (.leaf 41804642880)) (.node 42135453360 (.leaf 42081732000) (.leaf 42222750570))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 43166391840 (.node 42833831040 (.node 42452897760 (.leaf 42368245920) (.leaf 42601038480)) (.node 43099879680 (.leaf 42876156960) (.leaf 43124821740))) (.node 43436352960 (.node 43241218020 (.leaf 43232904000) (.leaf 43299416160)) (.node 43593469920 (.leaf 43532208720) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 42286083840 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 44928964080 (.node 44526867840 (.node 44143289190 (.leaf 43881397560) (.leaf 44230586400)) (.node 44696171520 (.leaf 44588728800) (.leaf 44723558880))) (.node 45061988400 (.node 45028732320 (.leaf 44950127040) (.leaf 45045360360)) (.node 45161756640 (.leaf 45095244480) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 46558512000 (.node 46092926880 (.node 45806412960 (.leaf 45627341760) (.leaf 45860134320)) (.node 46325719440 (.leaf 46177578720) (.leaf 46415255040))) (.node 46891072800 (.node 46824560640 (.leaf 46600837920) (.leaf 46849502700)) (.node 46965898980 (.leaf 46957584960) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 45197570880 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 43765001280 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 48251548800 (.node 47489682240 (.node 47256889680 (.leaf 47161033920) (.leaf 47318150880)) (.node 47867970150 (.leaf 47606078520) (.leaf 47955267360))) (.node 48653645040 (.node 48420852480 (.leaf 48313409760) (.leaf 48448239840)) (.node 48753413280 (.leaf 48674808000) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 49531093920 (.node 48886437600 (.node 48819925440 (.leaf 48786669360) (.leaf 48853181520)) (.node 49106977920 (.leaf 48922251840) (.leaf 49352022720))) (.node 50050400400 (.node 49598508960 (.leaf 49584815280) (.leaf 49817607840)) (.node 50283192960 (.leaf 50139936000) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 48770041320 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 51214363200 (.node 50690579940 (.node 50615753760 (.leaf 50574183660) (.leaf 50682265920)) (.node 50885714880 (.leaf 50748778080) (.leaf 50981570640))) (.node 51796344600 (.node 51592651110 (.leaf 51330759480) (.leaf 51679948320)) (.node 52145533440 (.leaf 51976229760) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 53076703680 (.node 52577862480 (.node 52511350320 (.leaf 52494722280) (.leaf 52544606400)) (.node 52646932800 (.leaf 52611118560) (.leaf 52831658880))) (.node 53513189730 (.node 53309496240 (.leaf 53255774880) (.leaf 53323189920)) (.node 53775081360 (.leaf 53542288800) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 52399488960 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 50325518880 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 47024097120 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 54620485920 (.node 54406946880 (.node 54050199840 (.leaf 54007873920) (.leaf 54340434720)) (.node 54473459040 (.leaf 54415260900) (.leaf 54610395840))) (.node 55317332070 (.node 54939044160 (.leaf 54706251600) (.leaf 55055440440)) (.node 55700910720 (.leaf 55404629280) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 56371613760 (.node 56236031280 (.node 56124169920 (.leaf 55870214400) (.leaf 56219403240)) (.node 56302543440 (.leaf 56269287360) (.leaf 56335799520))) (.node 57047870880 (.node 56980455840 (.leaf 56801384640) (.leaf 57034177200)) (.node 57266969760 (.leaf 57237870690) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 55760664960 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 58198140000 (.node 57965347440 (.node 57732554880 (.leaf 57589297920) (.leaf 57774880800)) (.node 58131627840 (.leaf 58065115680) (.leaf 58139941860))) (.node 58663725120 (.node 58264652160 (.leaf 58256338140) (.leaf 58345166880)) (.node 58896517680 (.leaf 58780121400) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 60060480480 (.node 59848850880 (.node 59485345920 (.leaf 59362102800) (.leaf 59594895360)) (.node 59993968320 (.leaf 59944084200) (.leaf 60027224400))) (.node 60705136800 (.node 60272110080 (.leaf 60133993920) (.leaf 60526065600)) (.node 60772551840 (.leaf 60758858160) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 59129310240 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 57499762320 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 61789796640 (.node 61340839560 (.node 61224443280 (.leaf 60991650720) (.leaf 61313978880)) (.node 61499561760 (.leaf 61457235840) (.leaf 61690028400))) (.node 61981019100 (.node 61864622820 (.leaf 61856308800) (.leaf 61922820960)) (.node 62272009800 (.leaf 61989333120) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 63573531840 (.node 62853991200 (.node 62531663040 (.leaf 62504802360) (.leaf 62621198640)) (.node 63210026880 (.leaf 63086783760) (.leaf 63319576320))) (.node 63785161440 (.node 63718649280 (.leaf 63668765160) (.leaf 63751905360)) (.node 63858674880 (.leaf 63818417520) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 62388406080 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 65038659840 (.node 64483539120 (.node 64250746560 (.leaf 63996791040) (.leaf 64429817760)) (.node 64716331680 (.leaf 64687232610) (.leaf 64949124240))) (.node 65414709360 (.node 65181916800 (.leaf 65065520520) (.leaf 65224242720)) (.node 65589303780 (.leaf 65580989760) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 66811464720 (.node 66229483320 (.node 65714014080 (.leaf 65705700060) (.leaf 66113087040)) (.node 66345879600 (.leaf 66256344000) (.leaf 66607771230))) (.node 67393446120 (.node 67044257280 (.leaf 66934707840) (.leaf 67298212800)) (.node 67509842400 (.leaf 67476586320) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 65647501920 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 63901557720 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 60962551650 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 53864616960 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 40971490560 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 45 8 22813670880) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (45 * maximumGapScale : ℕ) 21
      (8 * (maximumGapScale / 10) : ℕ) 61690028400 =
      [0, 698377680, 2793510720, 7682154480, 11639628000, 15829894080, 17459442000, 27236729520, 28400692320, 34918884000, 35617261680, 37712394720, 38876357520, 39109150080, 41204283120, 41204283120, 64017954000, 67044257280, 78683885280, 86598832320, 89159550480] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 45 8 61690028400 = 22813670880 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 45 8 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 45 8 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 45 8 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 45 8 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 45 8 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 45 8 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 45 8 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 45 8 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 45 8 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 45 8 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 45 8 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 45 8 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 45 8 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 45 8 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 45 8 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 45 8 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 45 8 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 45 8 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 45 8 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 45 8 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 45 8 20 phases = true := by
  decide +kernel

theorem exactSample_45_8 :
    ramseyMaxGap ((45 : ℕ) : ℝ) 21 (((8 : ℕ) : ℝ)/10) =
      ((22813670880 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 45 8 (by decide) 22813670880 61690028400 phases ?_ phasesBound witnessGap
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
