import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 190466640 (.node 87297210 (.node 58198140 (.leaf 0) (.leaf 77597520)) (.node 133024320 (.leaf 116396280) (.leaf 148140720))) (.node 365816880 (.node 336255920 (.leaf 232792560) (.leaf 355314960)) (.node 432329040 (.leaf 387987600) .empty)))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 598609440 (.node 543182640 (.node 465585120 (.leaf 451891440) (.leaf 523783260)) (.node 581981400 (.leaf 552882330) .empty)) (.node 831402000 (.node 698377680 (.leaf 613725840) (.leaf 801841040)) (.node 897914160 (.leaf 853572720) .empty)))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 439719280 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 1064194560 (.node 989368380 (.node 931170240 (.leaf 917476560) (.leaf 964426320)) (.node 1047566520 (.leaf 1018467450) .empty)) (.node 1296987120 (.node 1163962800 (.leaf 1079310960) (.leaf 1267426160)) (.node 1363499280 (.leaf 1319157840) .empty)))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 1484052570 (.node 1454953500 (.node 1396755360 (.leaf 1383061680) (.leaf 1430011440)) (.node 1482521040 (.leaf 1474352880) .empty)) (.node 1603682080 (.node 1513151640 (.leaf 1502570160) (.leaf 1544896080)) (.node 1762572240 (.leaf 1629547920) .empty)))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 1370889520 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 905304400 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 1939938000 (.node 1862340480 (.node 1829084400 (.leaf 1784742960) (.leaf 1836474640)) (.node 1920538620 (.leaf 1895596560) .empty)) (.node 1978736760 (.node 1949637690 (.leaf 1948106160) (.leaf 1968155280)) (.node 2069267200 (.leaf 2010481200) .empty)))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 2327925600 (.node 2250328080 (.node 2228157360 (.leaf 2172730560) (.leaf 2232069840)) (.node 2302059760 (.leaf 2294669520) .empty)) (.node 2444321880 (.node 2405523120 (.leaf 2361181680) (.leaf 2433740400)) (.node 2534852320 (.leaf 2476066320) .empty)))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 2095133040 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 2767644880 (.node 2697654960 (.node 2638315680 (.leaf 2593974240) (.leaf 2693742480)) (.node 2760254640 (.leaf 2715913200) .empty)) (.node 2899325520 (.node 2826766800 (.leaf 2793510720) (.leaf 2871108240)) (.node 2941651440 (.leaf 2909907000) .empty)))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 3233230000 (.node 3163240080 (.node 3075312240 (.leaf 3059559360) (.leaf 3103900800)) (.node 3225839760 (.leaf 3181498320) .empty)) (.node 3336693360 (.node 3284961680 (.leaf 3259095840) (.leaf 3292351920)) (.node 3375492120 (.leaf 3364910640) .empty)))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 3026303280 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 2560718160 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 1766484720 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 3750546800 (.node 3569485920 (.node 3540897360 (.leaf 3525144480) (.leaf 3546663120)) (.node 3698815120 (.leaf 3647083440) (.leaf 3724680960))) (.node 3841077240 (.node 3802278480 (.leaf 3757937040) (.leaf 3830495760)) (.node 3899275380 (.leaf 3870176310) .empty)))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 4223522160 (.node 4112668560 (.node 4012248240 (.leaf 3990729600) (.leaf 4035071040)) (.node 4216131920 (.leaf 4164400240) .empty)) (.node 4306662360 (.node 4267863600 (.leaf 4253754960) (.leaf 4296080880)) (.node 4364860500 (.leaf 4335761430) .empty)))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 3957473520 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 4689107280 (.node 4578253680 (.node 4477833360 (.leaf 4456314720) (.leaf 4500656160)) (.node 4668103440 (.leaf 4629985360) .empty)) (.node 4761666000 (.node 4733448720 (.leaf 4719340080) (.leaf 4755619440)) (.node 4801346550 (.leaf 4772247480) .empty)))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 5154692400 (.node 4966241280 (.node 4921899840 (.leaf 4888643760) (.leaf 4943418480)) (.node 5133688560 (.leaf 5121436320) .empty)) (.node 5227251120 (.node 5199033840 (.leaf 5184925200) (.leaf 5221204560)) (.node 5266931670 (.leaf 5237832600) .empty)))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 4830445620 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 4423058640 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 5620277520 (.node 5387484960 (.node 5326841520 (.leaf 5296030740) (.leaf 5354228880)) (.node 5587021440 (.leaf 5431826400) .empty)) (.node 5692836240 (.node 5664618960 (.leaf 5650510320) (.leaf 5686789680)) (.node 5732516790 (.leaf 5703417720) .empty)))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 6085862640 (.node 5897411520 (.node 5792426640 (.leaf 5761615860) (.leaf 5819814000)) (.node 6052606560 (.leaf 5936210280) .empty)) (.node 6152374800 (.node 6116095440 (.leaf 6091405320) (.leaf 6130204080)) (.node 6218886960 (.leaf 6169002840) .empty)))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 5753301840 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 6551447760 (.node 6285399120 (.node 6258011760 (.leaf 6233667440) (.leaf 6260894640)) (.node 6518191680 (.leaf 6362996640) .empty)) (.node 6617959920 (.node 6581680560 (.leaf 6556990440) (.leaf 6595789200)) (.node 6647520880 (.leaf 6634587960) .empty)))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 6917264640 (.node 6726479760 (.node 6699252560 (.leaf 6692786100) (.leaf 6723596880)) (.node 6828581760 (.leaf 6750984240) .empty)) (.node 7022575560 (.node 7004939760 (.leaf 6983776800) (.leaf 7017032880)) (.node 7061374320 (.leaf 7047265680) .empty)))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 6684472080 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 6227200980 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 5287716720 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 3491888400 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 7382849760 (.node 7158371220 (.node 7113106000 (.leaf 7107019920) (.leaf 7150057200)) (.node 7216569360 (.leaf 7164837680) (.leaf 7294166880))) (.node 7512850800 (.node 7470524880 (.leaf 7449361920) (.leaf 7488160680)) (.node 7549130160 (.leaf 7526959440) .empty)))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 7759752000 (.node 7630422800 (.node 7615642320 (.leaf 7578691120) (.leaf 7623956340)) (.node 7682154480 (.leaf 7653055410) .empty)) (.node 7936110000 (.node 7853685840 (.leaf 7848434880) (.leaf 7914947040)) (.node 7978435920 (.leaf 7953745800) .empty)))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 7572605040 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 8225337120 (.node 8096007920 (.node 8081227440 (.leaf 8038190160) (.leaf 8089541460)) (.node 8147739600 (.leaf 8118640530) .empty)) (.node 8328800480 (.node 8314020000 (.leaf 8302934640) (.leaf 8319270960)) (.node 8401695120 (.leaf 8380532160) .empty)))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 8584225650 (.node 8546812560 (.node 8458129680 (.leaf 8444021040) (.leaf 8503775280)) (.node 8561593040 (.leaf 8555126580) .empty)) (.node 8779605120 (.node 8690922240 (.leaf 8613324720) (.leaf 8768519760)) (.node 8846117280 (.leaf 8794385600) .empty)))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 8419330920 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 7992544560 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 9027178160 (.node 8962513560 (.node 8887198320 (.leaf 8884916040) (.leaf 8923714800)) (.node 9020711700 (.leaf 9012397680) .empty)) (.node 9245190240 (.node 9078909840 (.leaf 9049810770) (.leaf 9234104880)) (.node 9311702400 (.leaf 9259970720) .empty)))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 9492763280 (.node 9446477040 (.node 9352783440 (.leaf 9350501160) (.leaf 9389299920)) (.node 9486296820 (.leaf 9477982800) .empty)) (.node 9611007120 (.node 9544494960 (.leaf 9515395890) (.leaf 9596226640)) (.node 9710775360 (.leaf 9699690000) .empty)))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 9332865360 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 9958348400 (.node 9818368560 (.node 9798450480 (.leaf 9777287520) (.leaf 9816086280)) (.node 9943567920 (.leaf 9912062160) .empty)) (.node 10165275120 (.node 10061811760 (.leaf 10010080080) (.leaf 10076592240)) (.node 10264035600 (.leaf 10221709680) .empty)))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 21028927920 (.node 10475665200 (.node 10409153040 (.leaf 10320470160) (.leaf 10423933520)) (.node 20977196240 (.leaf 20965024080) .empty)) (.node 21080659600 (.node 21061600560 (.leaf 21051098640) (.leaf 21067726680)) (.node 21222921720 (.leaf 21184122960) .empty)))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 10283953680 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 9756124560 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 8867280240 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 21416915520 (.node 21339318000 (.node 21283891200 (.leaf 21268774800) (.leaf 21300519240)) (.node 21358717380 (.leaf 21348447120) .empty)) (.node 21546244720 (.node 21494513040 (.leaf 21442781360) (.leaf 21516683760)) (.node 21688506840 (.leaf 21649708080) .empty)))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 21824302500 (.node 21779037280 (.node 21749476320 (.leaf 21734359920) (.leaf 21766104360)) (.node 21814032240 (.leaf 21804903120) .empty)) (.node 22011829840 (.node 21960098160 (.leaf 21882500640) (.leaf 21982268880)) (.node 22115293200 (.leaf 22048781040) .empty)))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 21692034000 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 22279617360 (.node 22215061440 (.node 22188806640 (.leaf 22157619120) (.leaf 22199945040)) (.node 22270488240 (.leaf 22244622400) .empty)) (.node 22447854000 (.node 22348085760 (.leaf 22289887620) (.leaf 22425683280)) (.node 22514366160 (.leaf 22477414960) .empty)))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 22745202480 (.node 22680646560 (.node 22623204240 (.leaf 22619677080) (.leaf 22654391760)) (.node 22736073360 (.leaf 22710207520) .empty)) (.node 22891268400 (.node 22784571810 (.leaf 22755472740) (.leaf 22813670880)) (.node 22943000080 (.leaf 22913439120) .empty)))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 22580878320 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 22154091960 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 23279256000 (.node 23128625520 (.node 23085262200 (.leaf 23046463440) (.leaf 23088789360)) (.node 23250156930 (.leaf 23221057860) .empty)) (.node 23445536400 (.node 23379024240 (.leaf 23356853520) (.leaf 23408585200)) (.node 23512048560 (.leaf 23460316880) .empty)))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 23822438640 (.node 23715742050 (.node 23594210640 (.leaf 23554374480) (.leaf 23686642980)) (.node 23781597840 (.leaf 23744841120) .empty)) (.node 23925902000 (.node 23874170320 (.leaf 23844609360) (.leaf 23911121520)) (.node 24016432440 (.leaf 23977633680) .empty)))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 23550847320 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 24288023760 (.node 24181327170 (.node 24094029960 (.leaf 24059795760) (.leaf 24152228100)) (.node 24247182960 (.leaf 24210426240) .empty)) (.node 24391487120 (.node 24339755440 (.leaf 24310194480) (.leaf 24376706640)) (.node 24482017560 (.leaf 24443218800) .empty)))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 24842291760 (.node 24676011360 (.node 24617813220 (.leaf 24525380880) (.leaf 24646912290)) (.node 24805340560 (.leaf 24753608880) .empty)) (.node 25141596480 (.node 24947602680 (.leaf 24908803920) (.leaf 24951129840)) (.node 25607181600 (.leaf 25374389040) .empty)))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 24485544720 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 24019959600 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 22979951280 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 21226448880 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 7083545040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 13 1 6983776800) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (13 * maximumGapScale : ℕ) 21
      (1 * (maximumGapScale / 10) : ℕ) 25607181600 =
      [0, 0, 4423058640, 4423058640, 8380532160, 8380532160, 11872420560, 11872420560, 14898723840, 14898723840, 17459442000, 17459442000, 19554575040, 19554575040, 21184122960, 21184122960, 22348085760, 22348085760, 23046463440, 23046463440, 23279256000] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 13 1 25607181600 = 6983776800 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 13 1 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 13 1 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 13 1 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 13 1 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 13 1 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 13 1 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 13 1 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 13 1 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 13 1 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 13 1 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 13 1 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 13 1 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 13 1 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 13 1 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 13 1 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 13 1 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 13 1 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 13 1 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 13 1 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 13 1 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 13 1 20 phases = true := by
  decide +kernel

theorem exactSample_13_1 :
    ramseyMaxGap ((13 : ℕ) : ℝ) 21 (((1 : ℕ) : ℝ)/10) =
      ((6983776800 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 13 1 (by decide) 6983776800 25607181600 phases ?_ phasesBound witnessGap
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
