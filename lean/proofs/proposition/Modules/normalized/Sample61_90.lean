import PhaseCertificates

private def phasesLLLLL : PhaseTree := (.node 1293292000 (.node 831402000 (.node 716284800 (.node 581981400 (.leaf 537213600) .empty) (.leaf 775975200)) (.node 980179200 (.leaf 931170240) (.leaf 997682400))) (.node 2116296000 (.node 1904666400 (.node 1810608800 (.leaf 1551950400) .empty) (.leaf 2036934900)) (.node 2506996800 (.leaf 2327925600) (.leaf 2521919400))))

private theorem phasesLLLLLBound : phasesLLLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLLLR : PhaseTree := (.node 3724680960 (.node 3055402350 (.node 2993047200 (.node 2875672800 (.leaf 2738736000) .empty) (.leaf 3012609600)) (.node 3569485920 (.leaf 3491888400) (.leaf 3658168800))) (.node 4323290400 (.node 4190266080 (.leaf 4073869800) (.leaf 4297708800)) (.node 4526522000 (.leaf 4510355850) (.leaf 4888643760))))

private theorem phasesLLLLRBound : phasesLLLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLLL : PhaseTree := .node 2601799200 phasesLLLLL phasesLLLLR

private theorem phasesLLLLBound : phasesLLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLLL, PhaseTree.all, phasesLLLLLBound, phasesLLLLRBound]
  decide +kernel

private def phasesLLLRL : PhaseTree := (.node 5653533600 (.node 5502369600 (.node 5121436320 (.node 5043838800 (.leaf 4988412000) .empty) (.leaf 5290740000)) (.node 5528823300 (.leaf 5513508000) (.leaf 5587021440))) (.node 6285399120 (.node 6088420800 (.leaf 6013807800) (.leaf 6207801600)) (.node 6362996640 (.leaf 6318655200) (.leaf 6725118400))))

private theorem phasesLLLRLBound : phasesLLLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLLRR : PhaseTree := (.node 15025701600 (.node 14466394800 (.node 14355541200 (.node 14300114400 (.leaf 14083949880) .empty) (.leaf 14433138720)) (.node 14840525700 (.leaf 14814072000) (.leaf 14872858000))) (.node 15796638000 (.node 15237331200 (.leaf 15221052000) (.leaf 15630357600)) (.node 15858993150 (.leaf 15829894080) (.leaf 15907491600))))

private theorem phasesLLLRRBound : phasesLLLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLLR : PhaseTree := .node 6983776800 phasesLLLRL phasesLLLRR

private theorem phasesLLLRBound : phasesLLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLLR, PhaseTree.all, phasesLLLRLBound, phasesLLLRRBound]
  decide +kernel

private def phasesLLL : PhaseTree := .node 4966241280 phasesLLLL phasesLLLR

private theorem phasesLLLBound : phasesLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLL, PhaseTree.all, phasesLLLLBound, phasesLLLRBound]
  decide +kernel

private def phasesLLRLL : PhaseTree := (.node 17588771200 (.node 17071454400 (.node 16877460600 (.node 16554137600 (.leaf 16295479200) .empty) (.leaf 17011764000)) (.node 17226649440 (.leaf 17126881200) (.leaf 17330112800))) (.node 18332414100 (.node 18106088000 (.node 17847429600 (.leaf 17692234560) .empty) (.leaf 18200145600)) (.node 18411775200 (.leaf 18390612240) (.leaf 18457124400))))

private theorem phasesLLRLLBound : phasesLLRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLRLR : PhaseTree := (.node 19787367600 (.node 19308088800 (.node 18817398600 (.node 18802476000 (.leaf 18623404800) .empty) (.leaf 19088989920)) (.node 19581962400 (.leaf 19445025600) (.leaf 19718899200))) (.node 20461240800 (.node 19953648000 (.leaf 19864965120) (.leaf 20304684400)) (.node 20593188000 (.leaf 20485745280) (.leaf 20757336600))))

private theorem phasesLLRLRBound : phasesLLRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLRL : PhaseTree := .node 18468209760 phasesLLRLL phasesLLRLR

private theorem phasesLLRLBound : phasesLLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLRL, PhaseTree.all, phasesLLRLLBound, phasesLLRLRBound]
  decide +kernel

private def phasesLLRRL : PhaseTree := (.node 21824302500 (.node 21339318000 (.node 21242321100 (.node 21184122960 (.leaf 21117610800) .empty) (.leaf 21283891200)) (.node 21586219200 (.leaf 21374589600) (.leaf 21727305600))) (.node 22383900000 (.node 21985964000 (.leaf 21882500640) (.leaf 22260788550)) (.node 22562971200 (.leaf 22503280800) (.leaf 22580878320))))

private theorem phasesLLRRLBound : phasesLLRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLRRR : PhaseTree := (.node 23944377600 (.node 23401778400 (.node 23020597600 (.node 22761939200 (.leaf 22697274600) .empty) (.leaf 23279256000)) (.node 23744841120 (.leaf 23537914400) (.leaf 23900036160))) (.node 24249225000 (.node 24055231200 (.leaf 23977633680) (.leaf 24174612000)) (.node 24549033600 (.leaf 24353683200) (.leaf 24609499200))))

private theorem phasesLLRRRBound : phasesLLRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLLRR : PhaseTree := .node 22614134400 phasesLLRRL phasesLLRRR

private theorem phasesLLRRBound : phasesLLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLRR, PhaseTree.all, phasesLLRRLBound, phasesLLRRRBound]
  decide +kernel

private def phasesLLR : PhaseTree := .node 20805835050 phasesLLRL phasesLLRR

private theorem phasesLLRBound : phasesLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLLR, PhaseTree.all, phasesLLRLBound, phasesLLRRBound]
  decide +kernel

private def phasesLL : PhaseTree := .node 15927912000 phasesLLL phasesLLR

private theorem phasesLLBound : phasesLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLL, PhaseTree.all, phasesLLLBound, phasesLLRBound]
  decide +kernel

private def phasesLRLLL : PhaseTree := (.node 26144395200 (.node 25219194000 (.node 24972292800 (.node 24760663200 (.leaf 24734209500) .empty) (.leaf 25141596480)) (.node 25296791520 (.leaf 25274620800) (.leaf 25939742400))) (.node 27159132000 (.node 26604864000 (.node 26538351840 (.leaf 26189163000) .empty) (.leaf 26771144400)) (.node 27269985600 (.leaf 27207630450) (.leaf 27417790400))))

private theorem phasesLRLLLBound : phasesLRLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRLLR : PhaseTree := (.node 28284296040 (.node 28072044000 (.node 27798170400 (.node 27723477600 (.leaf 27661233600) .empty) (.leaf 27935107200)) (.node 28193765600 (.leaf 28146736800) (.leaf 28226097900))) (.node 28711082400 (.node 28600228800 (.leaf 28452424000) (.leaf 28662583950)) (.node 29099070000 (.leaf 28969740800) (.leaf 29265350400))))

private theorem phasesLRLLRBound : phasesLRLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRLL : PhaseTree := .node 27644116500 phasesLRLLL phasesLRLLR

private theorem phasesLRLLBound : phasesLRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRLL, PhaseTree.all, phasesLRLLLBound, phasesLRLLRBound]
  decide +kernel

private def phasesLRLRL : PhaseTree := (.node 31109551200 (.node 30595593600 (.node 29725819200 (.node 29681051400 (.leaf 29487057600) .empty) (.leaf 29930472000)) (.node 30728617920 (.leaf 30651020400) (.leaf 30875644800))) (.node 31516531200 (.node 31260715200 (.leaf 31136004900) (.leaf 31321180800)) (.node 31814983200 (.leaf 31620989400) (.leaf 31892580720))))

private theorem phasesLRLRLBound : phasesLRLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRLRR : PhaseTree := (.node 33289336080 (.node 32849616800 (.node 32332300000 (.node 32125373280 (.leaf 31970178240) .empty) (.leaf 32590958400)) (.node 33172939800 (.leaf 33108275200) (.leaf 33256080000))) (.node 33486314400 (.node 33366933600 (.leaf 33307243200) (.leaf 33422360400)) (.node 33609425850 (.leaf 33522128640) (.leaf 33884250400))))

private theorem phasesLRLRRBound : phasesLRLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRLR : PhaseTree := .node 31925836800 phasesLRLRL phasesLRLRR

private theorem phasesLRLRBound : phasesLRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRLR, PhaseTree.all, phasesLRLRLBound, phasesLRLRRBound]
  decide +kernel

private def phasesLRL : PhaseTree := .node 29331862560 phasesLRLL phasesLRLR

private theorem phasesLRLBound : phasesLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRL, PhaseTree.all, phasesLRLLBound, phasesLRLRBound]
  decide +kernel

private def phasesLRRLL : PhaseTree := (.node 34918884000 (.node 34627893300 (.node 34495624800 (.node 34283995200 (.leaf 34142908800) .empty) (.leaf 34586323200)) (.node 34752603600 (.leaf 34686091440) (.leaf 34763688960))) (.node 35384469120 (.node 35112877800 (.leaf 35097955200) (.leaf 35277026400)) (.node 35916566400 (.leaf 35408973600) (.leaf 36005249280))))

private theorem phasesLRRLLBound : phasesLRRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRRLR : PhaseTree := (.node 37402004640 (.node 36781224480 (.node 36288252000 (.node 36151315200 (.leaf 36082846800) .empty) (.leaf 36425188800)) (.node 37067738400 (.leaf 37052815800) (.leaf 37246809600))) (.node 37537800300 (.node 37458439200 (.leaf 37413090000) (.leaf 37479602160)) (.node 37764126400 (.leaf 37670068800) (.leaf 37881698400))))

private theorem phasesLRRLRBound : phasesLRRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRRL : PhaseTree := .node 36014378400 phasesLRRLL phasesLRRLR

private theorem phasesLRRLBound : phasesLRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRRL, PhaseTree.all, phasesLRRLLBound, phasesLRRLRBound]
  decide +kernel

private def phasesLRRRL : PhaseTree := (.node 38858450400 (.node 38556267750 (.node 38349511200 (.node 38281443200 (.leaf 38177979840) .empty) (.leaf 38540101600)) (.node 38743333200 (.leaf 38643564960) (.leaf 38798760000))) (.node 39316076800 (.node 38909613600 (.leaf 38876357520) (.leaf 38992753800)) (.node 39962722800 (.leaf 39574735200) (.leaf 40011221250))))

private theorem phasesLRRRLBound : phasesLRRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRRRR : PhaseTree := (.node 41056142400 (.node 40649162400 (.node 40544704200 (.node 40239856800 (.leaf 40073576400) .empty) (.leaf 40632883200)) (.node 40997356400 (.leaf 40844512800) (.leaf 41029688700))) (.node 41570100000 (.node 41437075680 (.leaf 41403819600) (.leaf 41514673200)) (.node 42484642200 (.leaf 42439874400) (.leaf 42678636000))))

private theorem phasesLRRRRBound : phasesLRRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesLRRR : PhaseTree := .node 40040320320 phasesLRRRL phasesLRRRR

private theorem phasesLRRRBound : phasesLRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRRR, PhaseTree.all, phasesLRRRLBound, phasesLRRRRBound]
  decide +kernel

private def phasesLRR : PhaseTree := .node 38022784800 phasesLRRL phasesLRRR

private theorem phasesLRRBound : phasesLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLRR, PhaseTree.all, phasesLRRLBound, phasesLRRRBound]
  decide +kernel

private def phasesLR : PhaseTree := .node 33987713760 phasesLRL phasesLRR

private theorem phasesLRBound : phasesLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesLR, PhaseTree.all, phasesLRLBound, phasesLRRBound]
  decide +kernel

private def phasesL : PhaseTree := .node 24676011360 phasesLL phasesLR

private theorem phasesLBound : phasesL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesL, PhaseTree.all, phasesLLBound, phasesLRBound]
  decide +kernel

private def phasesRLLLL : PhaseTree := (.node 44018956800 (.node 43565464800 (.node 43195952800 (.node 42900343200 (.leaf 42882840000) .empty) (.leaf 43454611200)) (.node 43939595700 (.leaf 43713269600) (.leaf 43971928000))) (.node 44504460000 (.node 44409657600 (.node 44367523200 (.leaf 44230586400) .empty) (.leaf 44424580200)) (.node 44747903200 (.leaf 44641396800) (.leaf 44778333600))))

private theorem phasesRLLLLBound : phasesRLLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLLLR : PhaseTree := (.node 46021298400 (.node 45560829600 (.node 45394549200 (.node 45006561600 (.leaf 44958063150) .empty) (.leaf 45472146720)) (.node 45823377600 (.leaf 45627341760) (.leaf 45976530600))) (.node 46413016650 (.node 46200369600 (.leaf 46092926880) (.leaf 46225951200)) (.node 46791304560 (.leaf 46429182800) (.leaf 46868902080))))

private theorem phasesRLLLRBound : phasesRLLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLLL : PhaseTree := .node 44895708000 phasesRLLLL phasesRLLLR

private theorem phasesRLLLBound : phasesRLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLLL, PhaseTree.all, phasesRLLLLBound, phasesRLLLRBound]
  decide +kernel

private def phasesRLLRL : PhaseTree := (.node 47991081600 (.node 47431484100 (.node 47193400800 (.node 47024097120 (.leaf 46946499600) .empty) (.leaf 47405030400)) (.node 47556194400 (.leaf 47489682240) (.leaf 47916468600))) (.node 48265657440 (.node 48188059920 (.leaf 48110462400) (.leaf 48221316000)) (.node 48886437600 (.leaf 48627779200) (.leaf 49145096000))))

private theorem phasesRLLRLBound : phasesRLLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLLRR : PhaseTree := (.node 50367844800 (.node 50216680800 (.node 49781793600 (.node 49662412800 (.leaf 49584815280) .empty) (.leaf 49856406600)) (.node 50341391100 (.leaf 50283192960) (.leaf 50356706400))) (.node 50881802400 (.node 50791104000 (.leaf 50579474400) (.leaf 50826375600)) (.node 50981570640 (.leaf 50903973120) (.leaf 51359858550))))

private theorem phasesRLLRRBound : phasesRLLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLLR : PhaseTree := .node 49551559200 phasesRLLRL phasesRLLRR

private theorem phasesRLLRBound : phasesRLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLLR, PhaseTree.all, phasesRLLRLBound, phasesRLLRRBound]
  decide +kernel

private def phasesRLL : PhaseTree := .node 46891072800 phasesRLLL phasesRLLR

private theorem phasesRLLBound : phasesRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLL, PhaseTree.all, phasesRLLLBound, phasesRLLRBound]
  decide +kernel

private def phasesRLRLL : PhaseTree := (.node 52720668000 (.node 52145533440 (.node 51796344600 (.node 51679948320 (.leaf 51572505600) .empty) (.leaf 51861009200)) (.node 52300728480 (.leaf 52212045600) (.leaf 52378326000))) (.node 53297244000 (.node 53076703680 (.node 52994541600 (.leaf 52857604800) .empty) (.leaf 53131478400)) (.node 53363217600 (.leaf 53348295000) (.leaf 53542288800))))

private theorem phasesRLRLLBound : phasesRLRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLRLR : PhaseTree := (.node 54939044160 (.node 54059605600 (.node 53833279500 (.node 53753918400 (.leaf 53708569200) .empty) (.leaf 53965548000)) (.node 54576922400 (.leaf 54318264000) (.leaf 54872532000))) (.node 55288233000 (.node 55094239200 (.leaf 55038812400) (.leaf 55153929600)) (.node 55870214400 (.leaf 55333000800) (.leaf 56202775200))))

private theorem phasesRLRLRBound : phasesRLRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLRL : PhaseTree := .node 53697483840 phasesRLRLL phasesRLRLR

private theorem phasesRLRLBound : phasesRLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLRL, PhaseTree.all, phasesRLRLLBound, phasesRLRLRBound]
  decide +kernel

private def phasesRLRRL : PhaseTree := (.node 57123712800 (.node 56743186500 (.node 56369055600 (.node 56335799520 (.leaf 56306700450) .empty) (.leaf 56684988360)) (.node 56928362400 (.leaf 56775518800) (.leaf 56944641600))) (.node 57732554880 (.node 57325167900 (.leaf 57139992000) (.leaf 57699298800)) (.node 57810152400 (.leaf 57761653950) (.leaf 57830572800))))

private theorem phasesRLRRLBound : phasesRLRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLRRR : PhaseTree := (.node 60008748800 (.node 59129310240 (.node 58974115200 (.node 58914424800 (.leaf 58780121400) .empty) (.leaf 59029542000)) (.node 59491432000 (.leaf 59195822400) (.leaf 59750090400))) (.node 60314436000 (.node 60235074900 (.leaf 60102806400) (.leaf 60293273040)) (.node 60370870560 (.leaf 60359785200) (.leaf 60526065600))))

private theorem phasesRLRRRBound : phasesRLRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRLRR : PhaseTree := .node 58198140000 phasesRLRRL phasesRLRRR

private theorem phasesRLRRBound : phasesRLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLRR, PhaseTree.all, phasesRLRRLBound, phasesRLRRRBound]
  decide +kernel

private def phasesRLR : PhaseTree := .node 56258202000 phasesRLRL phasesRLRR

private theorem phasesRLRBound : phasesRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRLR, PhaseTree.all, phasesRLRLBound, phasesRLRRBound]
  decide +kernel

private def phasesRL : PhaseTree := .node 51546924000 phasesRLL phasesRLR

private theorem phasesRLBound : phasesRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRL, PhaseTree.all, phasesRLLBound, phasesRLRBound]
  decide +kernel

private def phasesRRLLL : PhaseTree := (.node 61767625920 (.node 61210749600 (.node 60991650720 (.node 60771110400 (.leaf 60720059400) .empty) (.leaf 61073812800)) (.node 61484623200 (.leaf 61347686400) (.leaf 61690028400))) (.node 62388406080 (.node 62207345200 (.node 61922820960 (.leaf 61856308800) .empty) (.leaf 62272009800)) (.node 62708495850 (.leaf 62495848800) (.leaf 63086783760))))

private theorem phasesRRLLLBound : phasesRRLLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRLLR : PhaseTree := (.node 63785161440 (.node 63488880000 (.node 63241978800 (.node 63186552000 (.leaf 63164381280) .empty) (.leaf 63277250400)) (.node 63700509600 (.leaf 63629966400) (.leaf 63726963300))) (.node 64211947800 (.node 63888624800 (.leaf 63851673600) (.leaf 64163449350)) (.node 64405941600 (.leaf 64286560800) (.leaf 64483539120))))

private theorem phasesRRLLRBound : phasesRRLLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRLL : PhaseTree := .node 63144981900 phasesRRLLL phasesRRLLR

private theorem phasesRRLLBound : phasesRRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRLL, PhaseTree.all, phasesRRLLLBound, phasesRRLLRBound]
  decide +kernel

private def phasesRRLRL : PhaseTree := (.node 65880294480 (.node 65440575200 (.node 65181916800 (.node 64923258400 (.leaf 64664600000) .empty) (.leaf 65304439200)) (.node 65802696960 (.leaf 65647501920) (.leaf 65847038400))) (.node 66256344000 (.node 66077272800 (.leaf 65957892000) (.leaf 66151885800)) (.node 66512160000 (.leaf 66451694400) (.leaf 66578672160))))

private theorem phasesRRLRLBound : phasesRRLRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRLRR : PhaseTree := (.node 67842403200 (.node 67177281600 (.node 67044257280 (.node 66874953600 (.leaf 66663324000) .empty) (.leaf 67121854800)) (.node 67277049840 (.leaf 67199452320) (.leaf 67639171600))) (.node 68244976800 (.node 68047056000 (.leaf 67867984800) (.leaf 68091823800)) (.node 68507524800 (.leaf 68441012640) (.leaf 68673805200))))

private theorem phasesRRLRRBound : phasesRRLRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRLR : PhaseTree := .node 66636870300 phasesRRLRL phasesRRLRR

private theorem phasesRRLRBound : phasesRRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRLR, PhaseTree.all, phasesRRLRLBound, phasesRRLRRBound]
  decide +kernel

private def phasesRRL : PhaseTree := .node 64516795200 phasesRRLL phasesRRLR

private theorem phasesRRLBound : phasesRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRL, PhaseTree.all, phasesRRLLBound, phasesRRLRBound]
  decide +kernel

private def phasesRRRLL : PhaseTree := (.node 70096426400 (.node 69563894400 (.node 69320451200 (.node 69172646400 (.leaf 69110291250) .empty) (.leaf 69426957600)) (.node 69837768000 (.leaf 69700831200) (.leaf 70049397600))) (.node 70613743200 (.node 70355084800 (.leaf 70128758700) (.leaf 70502889600)) (.node 70885334520 (.leaf 70872401600) (.leaf 71168011200))))

private theorem phasesRRRLLBound : phasesRRRLL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRRLR : PhaseTree := (.node 73012212000 (.node 72498254400 (.node 71628480000 (.node 71583712200 (.leaf 71389718400) .empty) (.leaf 71833132800)) (.node 72631278720 (.leaf 72553681200) (.leaf 72778305600))) (.node 73523650200 (.node 73223841600 (.leaf 73038665700) (.leaf 73419192000)) (.node 73872839040 (.leaf 73828497600) (.leaf 73994778000))))

private theorem phasesRRRLRBound : phasesRRRLR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRRL : PhaseTree := .node 71234523360 phasesRRRLL phasesRRRLR

private theorem phasesRRRLBound : phasesRRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRRL, PhaseTree.all, phasesRRRLLBound, phasesRRRLRBound]
  decide +kernel

private def phasesRRRRL : PhaseTree := (.node 75325021200 (.node 75158740800 (.node 74752277600 (.node 74493619200 (.leaf 74057133150) .empty) (.leaf 75075600600)) (.node 75209904000 (.leaf 75191996880) (.leaf 75269594400))) (.node 75718843200 (.node 75512086650 (.leaf 75424789440) (.leaf 75528252800)) (.node 75890374560 (.leaf 75786911200) (.leaf 76045569600))))

private theorem phasesRRRRLBound : phasesRRRRL.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRRRR : PhaseTree := (.node 76821544800 (.node 76588752240 (.node 76488984000 (.node 76398285600 (.leaf 76304228000) .empty) (.leaf 76530554100)) (.node 76655264400 (.leaf 76609915200) (.leaf 76666349760))) (.node 77287129920 (.node 77015538600 (.leaf 77000616000) (.leaf 77179687200)) (.node 77917039200 (.leaf 77780102400) (.leaf 77985507600))))

private theorem phasesRRRRRBound : phasesRRRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  decide +kernel

private def phasesRRRR : PhaseTree := .node 76186656000 phasesRRRRL phasesRRRRR

private theorem phasesRRRRBound : phasesRRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRRR, PhaseTree.all, phasesRRRRLBound, phasesRRRRRBound]
  decide +kernel

private def phasesRRR : PhaseTree := .node 74028034080 phasesRRRL phasesRRRR

private theorem phasesRRRBound : phasesRRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRRR, PhaseTree.all, phasesRRRLBound, phasesRRRRBound]
  decide +kernel

private def phasesRR : PhaseTree := .node 69061792800 phasesRRL phasesRRR

private theorem phasesRRBound : phasesRR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesRR, PhaseTree.all, phasesRRLBound, phasesRRRBound]
  decide +kernel

private def phasesR : PhaseTree := .node 60705136800 phasesRL phasesRR

private theorem phasesRBound : phasesR.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phasesR, PhaseTree.all, phasesRLBound, phasesRRBound]
  decide +kernel

private def phases : PhaseTree := .node 42833831040 phasesL phasesR

private theorem phasesBound : phases.all (phaseNatAtMost 61 90 30928154400) = true := by
  rw [phases, PhaseTree.all, phasesLBound, phasesRBound]
  decide +kernel

private theorem witnessPoints :
    intSortedPoints (61 * maximumGapScale : ℕ) 21
      (90 * (maximumGapScale / 10) : ℕ) 25939742400 =
      [0, 6318655200, 8979141600, 13634992800, 17625722400, 19621087200, 36249127200, 37911931200, 43565464800, 46891072800, 56535336000, 57533018400, 59528383200, 69837768000, 74493619200, 79814592000, 84137882400, 95112388800, 98105436000, 129033590400, 129033590400] := by
  decide +kernel

private theorem witnessGap : scaledGapAt 61 90 25939742400 = 30928154400 := by
  rw [scaledGapAt, intGap, witnessPoints]
  decide +kernel

private theorem cover_0 : phaseColumnInTree 61 90 0 phases = true := by
  decide +kernel

private theorem cover_1 : phaseColumnInTree 61 90 1 phases = true := by
  decide +kernel

private theorem cover_2 : phaseColumnInTree 61 90 2 phases = true := by
  decide +kernel

private theorem cover_3 : phaseColumnInTree 61 90 3 phases = true := by
  decide +kernel

private theorem cover_4 : phaseColumnInTree 61 90 4 phases = true := by
  decide +kernel

private theorem cover_5 : phaseColumnInTree 61 90 5 phases = true := by
  decide +kernel

private theorem cover_6 : phaseColumnInTree 61 90 6 phases = true := by
  decide +kernel

private theorem cover_7 : phaseColumnInTree 61 90 7 phases = true := by
  decide +kernel

private theorem cover_8 : phaseColumnInTree 61 90 8 phases = true := by
  decide +kernel

private theorem cover_9 : phaseColumnInTree 61 90 9 phases = true := by
  decide +kernel

private theorem cover_10 : phaseColumnInTree 61 90 10 phases = true := by
  decide +kernel

private theorem cover_11 : phaseColumnInTree 61 90 11 phases = true := by
  decide +kernel

private theorem cover_12 : phaseColumnInTree 61 90 12 phases = true := by
  decide +kernel

private theorem cover_13 : phaseColumnInTree 61 90 13 phases = true := by
  decide +kernel

private theorem cover_14 : phaseColumnInTree 61 90 14 phases = true := by
  decide +kernel

private theorem cover_15 : phaseColumnInTree 61 90 15 phases = true := by
  decide +kernel

private theorem cover_16 : phaseColumnInTree 61 90 16 phases = true := by
  decide +kernel

private theorem cover_17 : phaseColumnInTree 61 90 17 phases = true := by
  decide +kernel

private theorem cover_18 : phaseColumnInTree 61 90 18 phases = true := by
  decide +kernel

private theorem cover_19 : phaseColumnInTree 61 90 19 phases = true := by
  decide +kernel

private theorem cover_20 : phaseColumnInTree 61 90 20 phases = true := by
  decide +kernel

theorem exactSample_61_90 :
    ramseyMaxGap ((61 : ℕ) : ℝ) 21 (((90 : ℕ) : ℝ)/10) =
      ((30928154400 : ℤ) : ℝ)/maximumGapScale := by
  refine ramseySampleGap_eq_of_phaseTree 61 90 (by decide) 30928154400 25939742400 phases ?_ phasesBound witnessGap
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
