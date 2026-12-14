import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 620780160 (.node 320089770 (.node 219098880 (.leaf 0) (.leaf 296281440)) (.node 465585120 (.leaf 426786360) (.leaf 581981400))) (.node 814773960 (.node 686125440 (.leaf 644656320) (.leaf 775975200)) (.node 957036080 (.leaf 931170240) (.leaf 1163962800))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 2005597440 (.node 1424142720 (.node 1325126880 (.leaf 1293292000) (.leaf 1396755360)) (.node 1862340480 (.leaf 1629547920) (.leaf 1965803840))) (.node 2124232110 (.node 2095133040 (.leaf 2017535520) (.leaf 2116296000)) (.node 2327925600 (.leaf 2218376160) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 1269777600 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 3113600490 (.node 2741779040 (.node 2638315680 (.leaf 2618916300) (.leaf 2686068000)) (.node 3089792160 (.leaf 2793510720) (.leaf 3103900800))) (.node 3479636160 (.node 3259095840 (.leaf 3220297080) (.leaf 3414290880)) (.node 3724680960 (.leaf 3608284680) (.leaf 3750546800))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 4655851200 (.node 4118637600 (.node 4063288320 (.leaf 3957473520) (.leaf 4086802720)) (.node 4217653440 (.leaf 4190266080) (.leaf 4423058640))) (.node 4888643760 (.node 4799108160 (.leaf 4759314560) (.leaf 4811046240)) (.node 4917742830 (.leaf 4909806720) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 3936310560 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 2405523120 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 5535289760 (.node 5412427020 (.node 5121436320 (.leaf 5011886880) (.leaf 5199033840)) (.node 5479578720 (.leaf 5431826400) (.leaf 5483558080))) (.node 6013807800 (.node 5883302880 (.leaf 5587021440) (.leaf 5897411520)) (.node 6160049280 (.leaf 6052606560) (.leaf 6207801600))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 6856799040 (.node 6544057520 (.node 6401795400 (.leaf 6227200980) (.leaf 6518191680)) (.node 6750984240 (.leaf 6729821280) (.leaf 6828581760))) (.node 7011164160 (.node 6912148320 (.leaf 6880313440) (.leaf 6983776800)) (.node 7449361920 (.leaf 7216569360) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 6216930720 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 8205937740 (.node 7703317440 (.node 7604556960 (.leaf 7592618880) (.leaf 7682154480)) (.node 7767920160 (.leaf 7711253550) (.leaf 7914947040))) (.node 8380532160 (.node 8273089440 (.leaf 8225337120) (.leaf 8277068800)) (.node 8535727200 (.leaf 8419330920) (.leaf 8676813600))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 9195306120 (.node 8953560000 (.node 8807318520 (.leaf 8729721000) (.leaf 8846117280)) (.node 9010441440 (.leaf 9001312320) (.leaf 9020711700))) (.node 9544494960 (.node 9311702400 (.leaf 9262693440) (.leaf 9523332000)) (.node 9673824160 (.leaf 9622092480) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 8690922240 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 7552825280 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 4974409440 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 10496828160 (.node 10346336000 (.node 10010080080 (.leaf 9804674880) (.leaf 10242872640)) (.node 10398067680 (.leaf 10386129600) (.leaf 10475665200))) (.node 10999448460 (.node 10708457760 (.leaf 10504764270) (.leaf 10824854040)) (.node 11018847840 (.leaf 11009718720) (.leaf 11066600160))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 11639628000 (.node 11343346560 (.node 11212841640 (.leaf 11174042880) (.leaf 11329237920)) (.node 11484432960 (.leaf 11470324320) (.leaf 11600829240))) (.node 11814222420 (.node 11794823040 (.leaf 11747070720) (.leaf 11803952160)) (.node 12056204160 (.leaf 11988816840) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 11070579520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 25658913280 (.node 12427541280 (.node 12316842720 (.leaf 12308906610) (.leaf 12415603200)) (.node 12570798240 (.leaf 12467334880) (.leaf 12803590800))) (.node 26072766720 (.node 25781776020 (.leaf 25714624320) (.leaf 25995169200)) (.node 26182316160 (.leaf 26157418560) (.leaf 26284396320))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 27075565440 (.node 26538351840 (.node 26395094880 (.leaf 26383156800) (.leaf 26415829440)) (.node 26771144400 (.leaf 26596549980) (.leaf 27003936960))) (.node 27469522080 (.node 27130914720 (.leaf 27107400320) (.leaf 27236729520)) (.node 27624717120 (.leaf 27585918360) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 26305559280 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 12105213120 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 28181593440 (.node 27973905960 (.node 27779912160 (.leaf 27756036000) (.leaf 27935107200)) (.node 28104410880 (.leaf 28080602550) (.leaf 28116168080))) (.node 28788679920 (.node 28452424000 (.leaf 28400692320) (.leaf 28575286740)) (.node 28950929280 (.leaf 28866277440) (.leaf 28975826880))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 29564655120 (.node 29188605600 (.node 29124935840 (.leaf 29099070000) (.leaf 29176667520)) (.node 29331862560 (.leaf 29209340160) (.leaf 29390060700))) (.node 29924425440 (.node 29869076160 (.leaf 29797447680) (.leaf 29900911040)) (.node 30180870720 (.leaf 30030240240) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 29077907040 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 30767416680 (.node 30549546720 (.node 30418227840 (.leaf 30379429080) (.leaf 30495825360)) (.node 30704113440 (.leaf 30573422880) (.leaf 30728617920))) (.node 30975104160 (.node 30897921600 (.leaf 30874113270) (.leaf 30909678800)) (.node 31230017280 (.leaf 31194203040) (.leaf 31245934720))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 31982116320 (.node 31744440000 (.node 31582190640 (.leaf 31426995600) (.leaf 31659788160)) (.node 31918446560 (.leaf 31892580720) (.leaf 31970178240))) (.node 32590958400 (.node 32183571420 (.leaf 32125373280) (.leaf 32358165840)) (.node 32662586880 (.leaf 32642690080) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 31368797460 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 30263032800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 27702314640 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 9777287520 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 33289336080 (.node 32974381440 (.node 32717936160 (.leaf 32694421760) (.leaf 32823750960)) (.node 33172939800 (.leaf 33056543520) (.leaf 33211738560))) (.node 33522128640 (.node 33366933600 (.leaf 33343057440) (.leaf 33497624160)) (.node 33667623990 (.leaf 33564454560) (.leaf 33691432320))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 34453298880 (.node 34039445440 (.node 33987713760 (.leaf 33768614880) (.leaf 34023528000)) (.node 34220506320 (.leaf 34162308180) (.leaf 34375701360))) (.node 34763688960 (.node 34686091440 (.leaf 34537950720) (.leaf 34711957280)) (.node 34973658720 (.leaf 34918884000) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 33703189520 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 35578462920 (.node 35436200800 (.node 35151676560 (.leaf 34992397440) (.leaf 35384469120)) (.node 35471766330 (.leaf 35456097600) (.leaf 35511446880))) (.node 35966450520 (.node 35767892160 (.leaf 35694859200) (.leaf 35850054240)) (.node 36082846800 (.leaf 36005249280) (.leaf 36136568160))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 37014017040 (.node 36781224480 (.node 36357965280 (.leaf 36315639360) (.leaf 36484943040)) (.node 36832956160 (.leaf 36817038720) (.leaf 36955818900))) (.node 37479602160 (.node 37246809600 (.leaf 37169212080) (.leaf 37331461440)) (.node 37505468000 (.leaf 37497509280) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 36160444320 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 34977082140 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 38249608320 (.node 37785908160 (.node 37767169440 (.leaf 37712394720) (.leaf 37770592860)) (.node 38177979840 (.leaf 37945187280) (.leaf 38229711520))) (.node 38488369920 (.node 38304957600 (.leaf 38265277050) (.leaf 38371973640)) (.node 38643564960 (.leaf 38561402880) (.leaf 38759961240))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 39574735200 (.node 39109150080 (.node 38930078880 (.leaf 38876357520) (.leaf 38953955040)) (.node 39280681440 (.leaf 39151476000) (.leaf 39341942640))) (.node 39766446720 (.node 39626466880 (.leaf 39610549440) (.leaf 39749329620)) (.node 39962722800 (.leaf 39807527760) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 38798760000 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 40564103580 (.node 40298978720 (.node 40273112880 (.leaf 40124972160) (.leaf 40291020000)) (.node 40505905440 (.leaf 40350710400) (.leaf 40560680160))) (.node 41126685600 (.node 41058787770 (.leaf 40971490560) (.leaf 41098468320)) (.node 41281880640 (.leaf 41165484360) (.leaf 41320679400))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 42074192160 (.node 41723589600 (.node 41669868240 (.leaf 41553471960) (.leaf 41695734080)) (.node 41902660800 (.leaf 41747465760) (.leaf 41944986720))) (.node 42419977600 (.node 42368245920 (.leaf 42135453360) (.leaf 42404060160)) (.node 42601038480 (.leaf 42559957440) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 41437075680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 40040320320 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 37557199680 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 43299416160 (.node 43066623600 (.node 42862930110 (.leaf 42833831040) (.leaf 42918482880)) (.node 43092489440 (.leaf 43084530720) (.leaf 43144221120))) (.node 43765001280 (.node 43357614300 (.leaf 43354190880) (.leaf 43568965440)) (.node 43891979040 (.leaf 43852298490) (.leaf 43920196320))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 44559234720 (.node 44463378960 (.node 44230586400 (.leaf 44075391360) (.leaf 44346982680)) (.node 44517100320 (.leaf 44489244800) (.leaf 44540976480))) (.node 45161756640 (.node 44738497440 (.leaf 44696171520) (.leaf 44928964080)) (.node 45213488320 (.leaf 45197570880) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 43958995080 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 45937731840 (.node 45656440830 (.node 45549744240 (.leaf 45394549200) (.leaf 45627341760)) (.node 45878041440 (.leaf 45711993600) (.leaf 45886000160))) (.node 46362476160 (.node 46151125020 (.leaf 46092926880) (.leaf 46222256080)) (.node 46713707040 (.leaf 46558512000) (.leaf 46752505800))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 47489682240 (.node 47231023840 (.node 47024097120 (.leaf 46965898980) (.leaf 47140493400)) (.node 47334487200 (.leaf 47282755520) (.leaf 47352745440))) (.node 47857249440 (.node 47567279760 (.leaf 47532008160) (.leaf 47722474800)) (.node 47991081600 (.leaf 47955267360) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 46868902080 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 45353468160 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 48671552160 (.node 48378526560 (.node 48188059920 (.leaf 48146978880) (.leaf 48343254960)) (.node 48449951550 (.leaf 48420852480) (.leaf 48505504320))) (.node 49015766800 (.node 48886437600 (.leaf 48679510880) (.leaf 48944635740)) (.node 49352022720 (.leaf 49158028920) (.leaf 49468419000))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 50127997920 (.node 49817607840 (.node 49662412800 (.leaf 49546016520) (.leaf 49759409700)) (.node 50024534560 (.leaf 49934004120) (.leaf 50032493280))) (.node 50360790480 (.node 50283192960 (.leaf 50146256160) (.leaf 50325518880)) (.node 50650760160 (.leaf 50515985520) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 49507217760 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 51299015040 (.node 51136765680 (.node 50800509760 (.leaf 50784592320) (.leaf 50981570640)) (.node 51214363200 (.leaf 51172037280) (.leaf 51243462270))) (.node 51679948320 (.node 51473021600 (.leaf 51465062880) (.leaf 51563552040)) (.node 51809277520 (.leaf 51738146460) (.leaf 51951539640))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 52826004000 (.node 52552920420 (.node 52300728480 (.leaf 52145533440) (.leaf 52339527240)) (.node 52727514840 (.leaf 52611118560) (.leaf 52818045280))) (.node 53154301200 (.node 53047604610 (.leaf 52939766880) (.leaf 53119029600)) (.node 53542288800 (.leaf 53309496240) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 51990338400 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 50748778080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 48006999040 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 42756233520 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 32678255610 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 35 6 15985089120) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (35 * maximumGapScale : ℕ) 21
      (6 * (maximumGapScale / 10) : ℕ) 37557199680 =
      [0, 0, 775975200, 4345461120, 9001312320, 12105213120, 15209113920, 17071454400, 17537039520, 18623404800, 19244184960, 21727305600, 37712394720, 37712394720, 42523440960, 50283192960, 55094239200, 69682572960, 71855303520, 75269594400, 76045569600] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 35 6 37557199680 = 15985089120 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 35 6 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 35 6 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 35 6 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 35 6 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 35 6 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 35 6 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 35 6 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 35 6 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 35 6 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 35 6 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 35 6 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 35 6 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 35 6 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 35 6 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 35 6 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 35 6 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 35 6 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 35 6 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 35 6 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 35 6 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 35 6 20 phases = true := by
  decide +kernel

theorem exactSample_35_6 :
    ramseyMaxGap ((35 : ℕ) : ℝ) 21 (((6 : ℕ) : ℝ)/10) =
      ((15985089120 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 35 6 (by decide) 15985089120 37557199680 phases ?_ phasesBound witnessGap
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
